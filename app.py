#!/usr/bin/env python3
"""
US Business, Website Health & Social Intelligence Portal (Unified Single-File Edition)
====================================================================================
Features:
  - Multi-source bulk discovery across all 50 U.S. states & 650+ major cities/hubs:
      1. Overture Maps (DuckDB + S3 Parquet / STAC)
      2. OpenStreetMap Overpass API (tiled bounding-box POI discovery)
      3. Multi-Grid Web & Local Search (DDGS + optional Serper.dev)
      4. CMS NPI Healthcare Registry (authorized officials + practice phones)
  - Real-time live website auditor with HTTP/HTTPS fallback, SSL inspection, latency
    measurement, parked-domain detection, and clear health statuses:
      * Live (Good)
      * Live (Slow)
      * Live (Redirect)
      * Blocked (WAF/Bot Protection)
      * Parked / For Sale
      * Broken (4xx/5xx/SSL)
      * Unreachable
      * No Website
  - Deep company + personal social profile discovery:
      * Extracts company LinkedIn, Facebook, Instagram, Threads, X/Twitter, YouTube
        from HTML anchors, JSON-LD sameAs, meta tags, footer icons, and Linktree/Beacons
        bio pages while blocking aggregator/directory domain pollution.
      * Extracts decision-makers (Founders, Owners, CEOs, Presidents, Directors, Partners)
        from JSON-LD, /about & /team pages, and NPI filings, then resolves their personal
        LinkedIn, Instagram, Facebook, and Threads profiles.
  - Persistent SQLite Master Vault with automatic aggregator-pollution repair, advanced
    filtering, and full CSV export (including dial-ready E.164 phone numbers).
  - Supports both Streamlit Web UI (`streamlit run app.py`) and CLI background harvesting
    (`python app.py --harvest --batches 3 --refresh-minutes 20`).
"""

import argparse
import hashlib
import html
import json
import os
import random
import re
import socket
import sqlite3
import ssl
import sys
import threading
import time
import traceback
from concurrent.futures import ThreadPoolExecutor, as_completed, TimeoutError as FutTimeout
from datetime import datetime, timedelta
from functools import lru_cache
from urllib.parse import parse_qs, unquote, urljoin, urlparse

import dns.resolver
import duckdb
import pandas as pd
import phonenumbers
import requests
import urllib3
from bs4 import BeautifulSoup
from ddgs import DDGS
from phonenumbers import PhoneNumberFormat as PNF

# Suppress insecure request warnings when probing sites with expired/self-signed SSL certs
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# Configure DuckDB memory cap before any connection is opened
os.environ.setdefault("DUCKDB_MEM", "650MB")

# ==============================================================================
# 1. GLOBAL CONSTANTS, HEADERS & BLOCKLISTS
# ==============================================================================

DB_PATH = os.environ.get("LEADS_DB_PATH", "leads_vault.db")
FALLBACK_RELEASE = os.environ.get("OVERTURE_RELEASE", "2026-09-23.1")
DISCOVERY_TIME_BUDGET = 150

WEB_SEARCH_URL = "https://serper.dev"
MAP_SEARCH_URL = "https://serper.dev"
NPI_API_URL = "https://hhs.gov"
OVERTURE_STAC_URL = "https://overturemaps.org"
OVERPASS_ENDPOINTS = (
    "https://overpass-api.de",
    "https://kumi.systems",
    "https://mail.ru",
)

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:132.0) Gecko/20100101 Firefox/132.0",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/129.0.0.0 Safari/537.36",
]


def get_headers(referer=""):
    h = {
        "User-Agent": random.choice(USER_AGENTS),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
        "Accept-Encoding": "gzip, deflate",
        "Connection": "keep-alive",
        "Upgrade-Insecure-Requests": "1",
    }
    if referer:
        h["Referer"] = referer
    return h


def get_serper_key():
    k = os.environ.get("SERPER_API_KEY", "")
    if not k:
        try:
            import streamlit as st
            k = str(st.secrets.get("SERPER_API_KEY", ""))
        except Exception:
            k = ""
    k = k.strip()
    return "" if (not k or k.startswith(("paste_", "your_"))) else k


# Domains that are directories, social networks, booking portals, or link-in-bio aggregators.
# A business should NEVER have one of these stored as its own primary company website domain.
AGGREGATOR_AND_DIRECTORY_DOMAINS = {
    "yelp.com", "yellowpages.com", "bbb.org", "mapquest.com", "facebook.com", "fb.com",
    "linkedin.com", "instagram.com", "twitter.com", "x.com", "youtube.com", "youtu.be",
    "tiktok.com", "threads.net", "indeed.com", "glassdoor.com", "chamberofcommerce.com",
    "dnb.com", "zoominfo.com", "crunchbase.com", "wikipedia.org", "reddit.com",
    "healthgrades.com", "zocdoc.com", "vitals.com", "webmd.com", "ratemds.com", "md.com",
    "healthtap.com", "sharecare.com", "npidb.org", "carelistings.com", "npino.com",
    "angi.com", "homeadvisor.com", "thumbtack.com", "houzz.com", "nextdoor.com", "manta.com",
    "care.com", "caring.com", "seniorly.com", "aplaceformom.com", "senioradvisor.com",
    "assistedliving.org", "seniorliving.com", "superpages.com", "bizapedia.com",
    "opencorporates.com", "buzzfile.com", "dandb.com", "alignable.com", "porch.com",
    "bark.com", "expertise.com", "birdeye.com", "pinterest.com", "tripadvisor.com",
    "usnews.com", "forbes.com", "medicare.gov", "cms.gov", "groupon.com", "hub.biz",
    "business.site", "linktr.ee", "beacons.ai", "bio.link", "taplink.cc", "campsite.bio",
    "snipfeed.co", "carrd.co", "zoom.us", "calendly.com", "acuityscheduling.com",
    "vagaro.com", "glossgenius.com", "fresha.com", "booksy.com", "mindbodyonline.com",
    "square.site", "squarespace.com", "wixsite.com", "weebly.com", "wordpress.com",
    "godaddysites.com", "poi.place", "placeweb.site", "youronlineservices.net",
    "yahoo.com", "google.com", "bing.com", "apple.com", "amazon.com", "ebay.com",
    "etsy.com", "shopify.com", "mylife.com", "whitepages.com", "spokeo.com", "beenverified.com",
    "yellowbook.com", "citysearch.com", "merchantcircle.com", "hotfrog.com", "brownbook.net",
    "https://us.com", "findopen.com", "showmelocal.com", "ezlocal.com", "tupalo.com",
    "foursquare.com", "waze.com", "moovitapp.com", "alltrails.com", "eventbrite.com",
    "meetup.com", "patreon.com", "substack.com", "medium.com", "github.com",
    "vimeo.com", "soundcloud.com", "spotify.com", "email.com", "domainmarket.com",
    "hugedomains.com", "dan.com", "sedo.com", "afternic.com", "godaddy.com", "namecheap.com",
}

# Link-in-bio domains that ARE useful to scrape for outbound social links, even though
# they are not the business's standalone corporate website.
BIO_AGGREGATOR_HOSTS = {
    "linktr.ee", "beacons.ai", "bio.link", "taplink.cc", "campsite.bio",
    "snipfeed.co", "linkin.bio", "solo.to", "msha.ke", "lnk.bio",
}

PARKED_DOMAIN_SIGNATURES = (
    "this domain is for sale",
    "buy this domain",
    "domain is parked",
    "parked free, courtesy of",
    "https://godaddy.com",
    "hugedomains.com",
    "domainmarket.com",
    "sedoparking.com",
    "bodis.com",
    "https://dan.com",
    "afternic.com",
    "inquire about this domain",
    "this web page is parked",
    "future home of something quite cool",
    "website coming soon",
    "account suspended",
    "cgi-sys/suspendedpage.cgi",
)

BAD_EMAIL_SUBSTRINGS = (
    "sentry", "example", "wixpress", "squarespace", "shopify", "wordpress", "wpengine",
    "godaddy", "bluehost", "hostgator", "john@doe", "jane@doe", "test@", "noreply",
    "no-reply", "donotreply", "do-not-reply", "mailer-daemon", "postmaster@", "abuse@",
    "webmaster@wix", "domain.com", "email.com", "yourdomain", "yourbusiness.com",
    "company.com", "you@company", "anthropic.com", "domainmarket.com",
    ".png", ".jpg", ".jpeg", ".gif", ".svg", ".webp", ".css", ".js",
)

BAD_SOCIAL_SUBSTRINGS = (
    "/sharer", "/share", "/intent/", "/login", "/signup", "/policies", "/help",
    "/watch?", "/hashtag/", "share.php", "/plugins/", "/dialog/", "/oauth",
    "/privacy", "/terms", "/cookie", "/ads/", "/business/help", "/tr?",
    "https://facebook.com", "https://linkedin.com", "https://linkedin.com",
)

BAD_SOCIAL_FIRST_SEGMENTS = {
    "tr", "plugins", "sharer", "share", "dialog", "login", "groups", "events", "hashtag",
    "watch", "reel", "reels", "explore", "p", "policies", "help", "privacy", "about",
    "business", "legal", "ads", "intent", "i", "home", "search", "profile.php", "public",
    "stories", "tv", "video", "videos", "photo", "photos", "permalink.php", "story.php",
    "sharer.php", "accounts", "v2.0", "v3.0", "v18.0", "embed", "tag", "feed", "web",
    "recover", "r.php", "directory", "pub", "jobs", "learning", "pulse", "salary",
}

GENERIC_BUSINESS_WORDS = {
    "care", "home", "health", "services", "service", "medical", "center", "centre",
    "inc", "llc", "ltd", "corp", "corporation", "pllc", "pc", "pa", "the", "and",
    "group", "clinic", "agency", "senior", "living", "company", "companies", "dental",
    "dentistry", "family", "associates", "solutions", "practice", "office", "offices",
    "usa", "america", "american", "national", "regional", "local", "pro", "pros",
    "best", "premier", "elite", "advanced", "total", "complete", "quality", "first",
    "new", "old", "north", "south", "east", "west", "central", "metro", "city", "county",
}

BLOCK_HTTP_CODES = {401, 403, 405, 406, 429, 503}

# ==============================================================================
# 2. COMPLETE 50-STATE GEOGRAPHY & BOUNDING BOXES
# ==============================================================================

STATE_HUBS = {
    "alabama": ("AL", ("Birmingham, AL", "Montgomery, AL", "Huntsville, AL", "Mobile, AL", "Tuscaloosa, AL", "Hoover, AL", "Dothan, AL", "Auburn, AL", "Decatur, AL", "Madison, AL")),
    "alaska": ("AK", ("Anchorage, AK", "Fairbanks, AK", "Juneau, AK", "Wasilla, AK", "Sitka, AK", "Ketchikan, AK")),
    "arizona": ("AZ", ("Phoenix, AZ", "Tucson, AZ", "Mesa, AZ", "Chandler, AZ", "Gilbert, AZ", "Glendale, AZ", "Scottsdale, AZ", "Peoria, AZ", "Tempe, AZ", "Surprise, AZ", "Yuma, AZ", "Flagstaff, AZ", "Goodyear, AZ", "Buckeye, AZ")),
    "arkansas": ("AR", ("Little Rock, AR", "Fayetteville, AR", "Fort Smith, AR", "Springdale, AR", "Jonesboro, AR", "Rogers, AR", "Conway, AR", "Bentonville, AR")),
    "california": ("CA", ("Los Angeles, CA", "San Francisco, CA", "San Diego, CA", "San Jose, CA", "Sacramento, CA", "Fresno, CA", "Long Beach, CA", "Oakland, CA", "Bakersfield, CA", "Anaheim, CA", "Irvine, CA", "Santa Ana, CA", "Riverside, CA", "Stockton, CA", "Chula Vista, CA", "Fremont, CA", "San Bernardino, CA", "Modesto, CA", "Fontana, CA", "Oxnard, CA", "Moreno Valley, CA", "Huntington Beach, CA", "Glendale, CA", "Santa Clarita, CA", "Oceanside, CA", "Rancho Cucamonga, CA", "Santa Rosa, CA", "Ontario, CA", "Elk Grove, CA", "Corona, CA")),
    "colorado": ("CO", ("Denver, CO", "Colorado Springs, CO", "Aurora, CO", "Fort Collins, CO", "Lakewood, CO", "Thornton, CO", "Arvada, CO", "Westminster, CO", "Pueblo, CO", "Boulder, CO", "Centennial, CO", "Greeley, CO", "Longmont, CO", "Loveland, CO")),
    "connecticut": ("CT", ("Bridgeport, CT", "Stamford, CT", "New Haven, CT", "Hartford, CT", "Waterbury, CT", "Norwalk, CT", "Danbury, CT", "New Britain, CT", "West Hartford, CT", "Greenwich, CT")),
    "delaware": ("DE", ("Wilmington, DE", "Dover, DE", "Newark, DE", "Middletown, DE", "Smyrna, DE", "Milford, DE")),
    "florida": ("FL", ("Miami, FL", "Orlando, FL", "Tampa, FL", "Jacksonville, FL", "Fort Lauderdale, FL", "St. Petersburg, FL", "Hialeah, FL", "Port St. Lucie, FL", "Cape Coral, FL", "Tallahassee, FL", "Pembroke Pines, FL", "Hollywood, FL", "Gainesville, FL", "Miramar, FL", "Coral Springs, FL", "Clearwater, FL", "Palm Bay, FL", "West Palm Beach, FL", "Lakeland, FL", "Pompano Beach, FL", "Davie, FL", "Boca Raton, FL", "Sunrise, FL", "Deltona, FL", "Plantation, FL", "Fort Myers, FL", "Sarasota, FL", "Naples, FL")),
    "georgia": ("GA", ("Atlanta, GA", "Augusta, GA", "Columbus, GA", "Macon, GA", "Savannah, GA", "Athens, GA", "Sandy Springs, GA", "Roswell, GA", "Johns Creek, GA", "Albany, GA", "Warner Robins, GA", "Alpharetta, GA", "Marietta, GA", "Valdosta, GA", "Smyrna, GA", "Brookhaven, GA")),
    "hawaii": ("HI", ("Honolulu, HI", "East Honolulu, HI", "Pearl City, HI", "Hilo, HI", "Kailua, HI", "Waipahu, HI", "Kahului, HI")),
    "idaho": ("ID", ("Boise, ID", "Meridian, ID", "Nampa, ID", "Idaho Falls, ID", "Caldwell, ID", "Pocatello, ID", "Coeur d'Alene, ID", "Twin Falls, ID")),
    "illinois": ("IL", ("Chicago, IL", "Aurora, IL", "Naperville, IL", "Joliet, IL", "Rockford, IL", "Springfield, IL", "Elgin, IL", "Peoria, IL", "Champaign, IL", "Waukegan, IL", "Cicero, IL", "Evanston, IL", "Schaumburg, IL", "Bloomington, IL", "Arlington Heights, IL", "Decatur, IL")),
    "indiana": ("IN", ("Indianapolis, IN", "Fort Wayne, IN", "Evansville, IN", "South Bend, IN", "Carmel, IN", "Fishers, IN", "Bloomington, IN", "Hammond, IN", "Gary, IN", "Lafayette, IN", "Muncie, IN", "Noblesville, IN", "Terre Haute, IN")),
    "iowa": ("IA", ("Des Moines, IA", "Cedar Rapids, IA", "Davenport, IA", "Sioux City, IA", "Iowa City, IA", "Waterloo, IA", "West Des Moines, IA", "Ames, IA", "Ankeny, IA")),
    "kansas": ("KS", ("Wichita, KS", "Overland Park, KS", "Kansas City, KS", "Olathe, KS", "Topeka, KS", "Lawrence, KS", "Shawnee, KS", "Manhattan, KS")),
    "kentucky": ("KY", ("Louisville, KY", "Lexington, KY", "Bowling Green, KY", "Owensboro, KY", "Covington, KY", "Richmond, KY", "Georgetown, KY", "Florence, KY")),
    "louisiana": ("LA", ("New Orleans, LA", "Baton Rouge, LA", "Shreveport, LA", "Metairie, LA", "Lafayette, LA", "Lake Charles, LA", "Kenner, LA", "Bossier City, LA", "Monroe, LA")),
    "maine": ("ME", ("Portland, ME", "Lewiston, ME", "Bangor, ME", "South Portland, ME", "Auburn, ME", "Biddeford, ME")),
    "maryland": ("MD", ("Baltimore, MD", "Columbia, MD", "Germantown, MD", "Silver Spring, MD", "Waldorf, MD", "Frederick, MD", "Ellicott City, MD", "Glen Burnie, MD", "Rockville, MD", "Bethesda, MD", "Gaithersburg, MD", "Bowie, MD", "Towson, MD")),
    "massachusetts": ("MA", ("Boston, MA", "Worcester, MA", "Springfield, MA", "Cambridge, MA", "Lowell, MA", "Brockton, MA", "New Bedford, MA", "Quincy, MA", "Lynn, MA", "Fall River, MA", "Newton, MA", "Somerville, MA", "Lawrence, MA", "Framingham, MA", "Haverhill, MA", "Waltham, MA")),
    "michigan": ("MI", ("Detroit, MI", "Grand Rapids, MI", "Warren, MI", "Sterling Heights, MI", "Ann Arbor, MI", "Lansing, MI", "Flint, MI", "Dearborn, MI", "Livonia, MI", "Troy, MI", "Westland, MI", "Kalamazoo, MI", "Farmington Hills, MI", "Southfield, MI", "Rochester Hills, MI")),
    "minnesota": ("MN", ("Minneapolis, MN", "St. Paul, MN", "Rochester, MN", "Duluth, MN", "Bloomington, MN", "Brooklyn Park, MN", "Plymouth, MN", "Woodbury, MN", "Maple Grove, MN", "St. Cloud, MN", "Eagan, MN")),
    "mississippi": ("MS", ("Jackson, MS", "Gulfport, MS", "Southaven, MS", "Biloxi, MS", "Hattiesburg, MS", "Olive Branch, MS", "Tupelo, MS", "Meridian, MS")),
    "missouri": ("MO", ("Kansas City, MO", "St. Louis, MO", "Springfield, MO", "Columbia, MO", "Independence, MO", "Lee's Summit, MO", "O'Fallon, MO", "St. Joseph, MO", "St. Charles, MO", "Blue Springs, MO", "Joplin, MO")),
    "montana": ("MT", ("Billings, MT", "Missoula, MT", "Great Falls, MT", "Bozeman, MT", "Butte, MT", "Helena, MT", "Kalispell, MT")),
    "nebraska": ("NE", ("Omaha, NE", "Lincoln, NE", "Bellevue, NE", "Grand Island, NE", "Kearney, NE", "Fremont, NE")),
    "nevada": ("NV", ("Las Vegas, NV", "Henderson, NV", "Reno, NV", "North Las Vegas, NV", "Sparks, NV", "Carson City, NV")),
    "new hampshire": ("NH", ("Manchester, NH", "Nashua, NH", "Concord, NH", "Dover, NH", "Rochester, NH", "Keene, NH", "Portsmouth, NH")),
    "new jersey": ("NJ", ("Newark, NJ", "Jersey City, NJ", "Paterson, NJ", "Elizabeth, NJ", "Edison, NJ", "Woodbridge, NJ", "Lakewood, NJ", "Toms River, NJ", "Hamilton, NJ", "Trenton, NJ", "Clifton, NJ", "Camden, NJ", "Brick, NJ", "Cherry Hill, NJ", "Passaic, NJ", "Hoboken, NJ")),
    "new mexico": ("NM", ("Albuquerque, NM", "Las Cruces, NM", "Rio Rancho, NM", "Santa Fe, NM", "Roswell, NM", "Farmington, NM")),
    "new york": ("NY", ("New York, NY", "Brooklyn, NY", "Queens, NY", "Bronx, NY", "Staten Island, NY", "Buffalo, NY", "Rochester, NY", "Yonkers, NY", "Syracuse, NY", "Albany, NY", "New Rochelle, NY", "Mount Vernon, NY", "Schenectady, NY", "Utica, NY", "White Plains, NY", "Hempstead, NY", "Troy, NY", "Niagara Falls, NY", "Binghamton, NY")),
    "north carolina": ("NC", ("Charlotte, NC", "Raleigh, NC", "Greensboro, NC", "Durham, NC", "Winston-Salem, NC", "Fayetteville, NC", "Cary, NC", "Wilmington, NC", "High Point, NC", "Concord, NC", "Asheville, NC", "Gastonia, NC", "Greenville, NC", "Jacksonville, NC", "Chapel Hill, NC")),
    "north dakota": ("ND", ("Fargo, ND", "Bismarck, ND", "Grand Forks, ND", "Minot, ND", "West Fargo, ND")),
    "ohio": ("OH", ("Columbus, OH", "Cleveland, OH", "Cincinnati, OH", "Toledo, OH", "Akron, OH", "Dayton, OH", "Parma, OH", "Canton, OH", "Youngstown, OH", "Lorain, OH", "Hamilton, OH", "Dublin, OH", "Springfield, OH", "Kettering, OH", "Elyria, OH")),
    "oklahoma": ("OK", ("Oklahoma City, OK", "Tulsa, OK", "Norman, OK", "Broken Arrow, OK", "Edmond, OK", "Lawton, OK", "Moore, OK", "Midwest City, OK")),
    "oregon": ("OR", ("Portland, OR", "Salem, OR", "Eugene, OR", "Gresham, OR", "Hillsboro, OR", "Beaverton, OR", "Bend, OR", "Medford, OR", "Springfield, OR", "Corvallis, OR")),
    "pennsylvania": ("PA", ("Philadelphia, PA", "Pittsburgh, PA", "Allentown, PA", "Reading, PA", "Erie, PA", "Upper Darby, PA", "Scranton, PA", "Bethlehem, PA", "Lancaster, PA", "Harrisburg, PA", "York, PA", "State College, PA", "Wilkes-Barre, PA", "Chester, PA")),
    "rhode island": ("RI", ("Providence, RI", "Warwick, RI", "Cranston, RI", "Pawtucket, RI", "East Providence, RI", "Woonsocket, RI")),
    "south carolina": ("SC", ("Charleston, SC", "Columbia, SC", "North Charleston, SC", "Mount Pleasant, SC", "Greenville, SC", "Rock Hill, SC", "Summerville, SC", "Goose Creek, SC", "Hilton Head Island, SC", "Spartanburg, SC", "Myrtle Beach, SC")),
    "south dakota": ("SD", ("Sioux Falls, SD", "Rapid City, SD", "Aberdeen, SD", "Brookings, SD", "Watertown, SD")),
    "tennessee": ("TN", ("Nashville, TN", "Memphis, TN", "Knoxville, TN", "Chattanooga, TN", "Clarksville, TN", "Murfreesboro, TN", "Franklin, TN", "Jackson, TN", "Johnson City, TN", "Bartlett, TN", "Hendersonville, TN", "Kingsport, TN")),
    "texas": ("TX", ("Houston, TX", "Dallas, TX", "Austin, TX", "San Antonio, TX", "Fort Worth, TX", "El Paso, TX", "Arlington, TX", "Corpus Christi, TX", "Plano, TX", "Lubbock, TX", "Irving, TX", "Laredo, TX", "Garland, TX", "Frisco, TX", "McKinney, TX", "Amarillo, TX", "Grand Prairie, TX", "Brownsville, TX", "Killeen, TX", "Pasadena, TX", "Mesquite, TX", "McAllen, TX", "Denton, TX", "Waco, TX", "Midland, TX", "Round Rock, TX")),
    "utah": ("UT", ("Salt Lake City, UT", "West Valley City, UT", "West Jordan, UT", "Provo, UT", "Sandy, UT", "Orem, UT", "Ogden, UT", "St. George, UT", "Layton, UT", "South Jordan, UT")),
    "vermont": ("VT", ("Burlington, VT", "South Burlington, VT", "Rutland, VT", "Barre, VT", "Montpelier, VT")),
    "virginia": ("VA", ("Virginia Beach, VA", "Chesapeake, VA", "Norfolk, VA", "Arlington, VA", "Richmond, VA", "Newport News, VA", "Alexandria, VA", "Hampton, VA", "Roanoke, VA", "Portsmouth, VA", "Suffolk, VA", "Lynchburg, VA", "Charlottesville, VA", "Fairfax, VA")),
    "washington": ("WA", ("Seattle, WA", "Spokane, WA", "Tacoma, WA", "Vancouver, WA", "Bellevue, WA", "Kent, WA", "Everett, WA", "Renton, WA", "Spokane Valley, WA", "Federal Way, WA", "Kirkland, WA", "Redmond, WA", "Bellingham, WA", "Yakima, WA")),
    "west virginia": ("WV", ("Charleston, WV", "Huntington, WV", "Morgantown, WV", "Parkersburg, WV", "Wheeling, WV", "Martinsburg, WV", "Fairmont, WV", "Beckley, WV", "Clarksburg, WV", "Princeton, WV", "Bluefield, WV", "Hurricane, WV")),
    "wisconsin": ("WI", ("Milwaukee, WI", "Madison, WI", "Green Bay, WI", "Kenosha, WI", "Racine, WI", "Appleton, WI", "Waukesha, WI", "Eau Claire, WI", "Oshkosh, WI", "Janesville, WI", "La Crosse, WI")),
    "wyoming": ("WY", ("Cheyenne, WY", "Casper, WY", "Laramie, WY", "Gillette, WY", "Rock Springs, WY", "Sheridan, WY")),
}

STATE_BBOX = {
    "AL": (-88.5, 30.2, -84.9, 35.0), "AK": (-179.2, 51.2, -129.9, 71.5),
    "AZ": (-114.9, 31.3, -109.0, 37.0), "AR": (-94.7, 33.0, -89.6, 36.5),
    "CA": (-124.5, 32.5, -114.1, 42.0), "CO": (-109.1, 36.9, -102.0, 41.0),
    "CT": (-73.8, 40.9, -71.8, 42.1), "DE": (-75.8, 38.4, -75.0, 39.9),
    "FL": (-87.7, 24.4, -80.0, 31.0), "GA": (-85.7, 30.3, -80.8, 35.0),
    "HI": (-160.3, 18.9, -154.8, 22.3), "ID": (-117.3, 41.9, -111.0, 49.0),
    "IL": (-91.6, 36.9, -87.0, 42.6), "IN": (-88.2, 37.7, -84.7, 41.8),
    "IA": (-96.7, 40.3, -90.1, 43.6), "KS": (-102.1, 36.9, -94.6, 40.0),
    "KY": (-89.6, 36.5, -81.9, 39.2), "LA": (-94.1, 28.9, -88.8, 33.1),
    "ME": (-71.1, 42.9, -66.9, 47.5), "MD": (-79.5, 37.9, -75.0, 39.8),
    "MA": (-73.6, 41.2, -69.9, 42.9), "MI": (-90.5, 41.6, -82.1, 48.4),
    "MN": (-97.3, 43.4, -89.4, 49.4), "MS": (-91.7, 30.1, -88.1, 35.0),
    "MO": (-95.8, 35.9, -89.1, 40.7), "MT": (-116.1, 44.3, -104.0, 49.0),
    "NE": (-104.1, 40.0, -95.3, 43.0), "NV": (-120.0, 35.0, -114.0, 42.0),
    "NH": (-72.6, 42.7, -70.7, 45.4), "NJ": (-75.6, 38.9, -73.8, 41.4),
    "NM": (-109.1, 31.3, -103.0, 37.0), "NY": (-79.8, 40.4, -71.8, 45.1),
    "NC": (-84.4, 33.8, -75.4, 36.6), "ND": (-104.1, 45.9, -96.5, 49.0),
    "OH": (-84.9, 38.4, -80.5, 42.0), "OK": (-103.0, 33.6, -94.4, 37.0),
    "OR": (-124.6, 41.9, -116.4, 46.3), "PA": (-80.6, 39.7, -74.6, 42.3),
    "RI": (-71.9, 41.1, -71.1, 42.1), "SC": (-83.4, 32.0, -78.5, 35.3),
    "SD": (-104.1, 42.4, -96.4, 46.0), "TN": (-90.4, 34.9, -81.6, 36.7),
    "TX": (-106.7, 25.8, -93.5, 36.5), "UT": (-114.1, 36.9, -109.0, 42.0),
    "VT": (-73.5, 42.7, -71.4, 45.1), "VA": (-83.7, 36.5, -75.2, 39.5),
    "WA": (-124.9, 45.5, -116.9, 49.1), "WV": (-82.7, 37.1, -77.7, 40.7),
    "WI": (-92.9, 42.4, -86.2, 47.4), "WY": (-111.1, 40.9, -104.0, 45.1),
}

CODE_TO_STATE_NAME = {code: name.title() for name, (code, _) in STATE_HUBS.items()}

# ==============================================================================
# 3. EXPANDED INDUSTRY TAXONOMY, OVERTURE STEMS & OSM TAGS
# ==============================================================================

INDUSTRY_TAXONOMY = {
    "it & technology": (
        "IT services", "managed IT provider", "software development company",
        "cybersecurity firm", "cloud consulting", "IT support", "SaaS company",
        "web development agency", "network solutions", "data analytics firm",
    ),
    "healthcare & medical": (
        "medical clinic", "healthcare provider", "urgent care", "hospital",
        "outpatient center", "primary care physician", "specialty clinic",
        "diagnostic center", "physical therapy", "rehabilitation center",
    ),
    "home care & senior care": (
        "home care agency", "home health care", "in-home senior care",
        "caregiver services", "assisted living facility", "hospice care",
        "skilled nursing facility", "elder care services", "memory care",
    ),
    "dental & orthodontics": (
        "dental clinic", "dentist", "family dentistry", "cosmetic dentist",
        "orthodontist", "pediatric dentist", "oral surgery", "endodontist",
    ),
    "restaurants & food": (
        "restaurant", "cafe", "bistro", "pizzeria", "steakhouse",
        "catering company", "bakery", "fast casual restaurant", "seafood restaurant",
    ),
    "plumbing": (
        "plumber", "plumbing company", "plumbing contractor", "drain cleaning",
        "water heater repair", "emergency plumber", "commercial plumbing",
    ),
    "hvac": (
        "HVAC contractor", "air conditioning repair", "heating and cooling",
        "furnace repair", "commercial HVAC", "duct cleaning", "AC installation",
    ),
    "cleaning & janitorial": (
        "cleaning company", "commercial cleaning", "janitorial services",
        "house cleaning", "maid service", "carpet cleaning", "office cleaning",
    ),
    "construction & contractors": (
        "general contractor", "construction company", "home builder",
        "remodeling contractor", "roofing contractor", "electrical contractor",
        "commercial construction", "painting contractor", "landscaping company",
    ),
    "agencies & marketing": (
        "digital marketing agency", "SEO agency", "advertising agency",
        "staffing agency", "recruiting agency", "PR agency", "branding agency",
        "social media marketing", "insurance agency", "creative agency",
    ),
    "legal & law": (
        "law firm", "attorney", "personal injury lawyer", "business attorney",
        "family law attorney", "immigration lawyer", "estate planning attorney",
    ),
    "finance & accounting": (
        "accounting firm", "CPA firm", "tax preparation", "bookkeeping service",
        "wealth management", "financial advisor", "mortgage broker",
    ),
    "real estate & property": (
        "real estate agency", "realtor", "property management company",
        "commercial real estate", "real estate brokerage", "home inspection",
    ),
    "automotive": (
        "auto repair shop", "car dealership", "auto body shop",
        "tire shop", "mechanic", "auto detailing", "collision center",
    ),
    "retail & ecommerce": (
        "retail store", "ecommerce brand", "boutique", "furniture store",
        "electronics store", "hardware store", "wholesale distributor",
    ),
    "logistics & transportation": (
        "trucking company", "freight broker", "logistics company",
        "moving company", "warehousing", "courier service", "supply chain",
    ),
    "beauty & wellness": (
        "hair salon", "med spa", "day spa", "fitness gym",
        "chiropractor", "yoga studio", "barbershop", "wellness center",
    ),
    "hospitality & hotels": (
        "hotel", "boutique hotel", "resort", "motel", "bed and breakfast",
        "event venue", "banquet hall", "vacation rental management",
    ),
    "education & training": (
        "private school", "preschool", "daycare center", "tutoring center",
        "trade school", "driving school", "music school", "martial arts studio",
    ),
    "manufacturing & industrial": (
        "manufacturing company", "machine shop", "metal fabrication",
        "packaging manufacturer", "industrial equipment supplier", "printing company",
    ),
}

INDUSTRY_STEMS = {
    "it & technology": ("software", "it_service", "computer", "cybersecurity", "web_design", "web_development", "internet_service", "telecommunication", "managed_it"),
    "healthcare & medical": ("clinic", "medical", "urgent_care", "hospital", "physician", "doctor", "diagnostic", "physical_therapy", "rehabilitation"),
    "home care & senior care": ("home_health", "home_care", "senior", "assisted_living", "nursing_home", "hospice", "caregiver", "elder", "memory_care"),
    "dental & orthodontics": ("dent", "orthodont", "oral_surg", "endodont"),
    "restaurants & food": ("restaurant", "cafe", "bistro", "pizza", "steakhouse", "catering", "bakery", "diner", "grill"),
    "plumbing": ("plumb", "drain", "water_heater"),
    "hvac": ("hvac", "heating", "air_conditioning", "furnace"),
    "cleaning & janitorial": ("cleaning", "janitor", "maid", "carpet_clean"),
    "construction & contractors": ("contractor", "construction", "builder", "remodel", "roofing", "electrician", "electrical", "painting", "landscap"),
    "agencies & marketing": ("marketing", "advertising", "seo", "staffing", "recruit", "public_relation", "branding", "insurance_agency", "creative_agency"),
    "legal & law": ("lawyer", "attorney", "law_firm", "legal", "notary"),
    "finance & accounting": ("account", "cpa", "tax", "bookkeep", "financial", "wealth", "mortgage"),
    "real estate & property": ("real_estate", "realtor", "property_management", "home_inspect"),
    "automotive": ("auto_repair", "car_dealer", "auto_body", "tire", "mechanic", "auto_detail", "automotive", "collision"),
    "retail & ecommerce": ("retail", "store", "boutique", "furniture", "electronics", "hardware", "wholesale"),
    "logistics & transportation": ("trucking", "freight", "logistics", "moving", "warehous", "courier", "shipping"),
    "beauty & wellness": ("salon", "spa", "gym", "fitness", "chiropract", "yoga", "barber", "beauty", "wellness"),
    "hospitality & hotels": ("hotel", "motel", "resort", "inn", "bed_and_breakfast", "event_venue"),
    "education & training": ("school", "preschool", "daycare", "child_care", "tutor", "academy", "training"),
    "manufacturing & industrial": ("manufactur", "machine_shop", "fabricat", "industrial", "print_shop", "printing"),
}

OSM_TAG_FILTERS = {
    "it & technology": ('["office"="it"]', '["office"="telecommunication"]', '["shop"="computer"]'),
    "healthcare & medical": ('["amenity"="clinic"]', '["amenity"="doctors"]', '["amenity"="hospital"]', '["healthcare"]'),
    "home care & senior care": ('["amenity"="social_facility"]', '["amenity"="nursing_home"]', '["social_facility"="assisted_living"]'),
    "dental & orthodontics": ('["amenity"="dentist"]', '["healthcare"="dentist"]'),
    "restaurants & food": ('["amenity"="restaurant"]', '["amenity"="cafe"]', '["amenity"="fast_food"]', '["shop"="bakery"]'),
    "plumbing": ('["craft"="plumber"]',),
    "hvac": ('["craft"="hvac"]',),
    "cleaning & janitorial": ('["craft"="cleaning"]', '["shop"="laundry"]'),
    "construction & contractors": ('["craft"="builder"]', '["craft"="roofer"]', '["craft"="electrician"]', '["craft"="painter"]', '["office"="construction_company"]'),
    "agencies & marketing": ('["office"="advertising_agency"]', '["office"="insurance"]', '["office"="employment_agency"]', '["office"="marketing"]'),
    "legal & law": ('["office"="lawyer"]', '["office"="notary"]'),
    "finance & accounting": ('["office"="accountant"]', '["office"="financial"]', '["office"="tax_advisor"]'),
    "real estate & property": ('["office"="estate_agent"]', '["office"="property_management"]'),
    "automotive": ('["shop"="car_repair"]', '["shop"="car"]', '["shop"="tyres"]'),
    "retail & ecommerce": ('["shop"="clothes"]', '["shop"="furniture"]', '["shop"="electronics"]', '["shop"="hardware"]', '["shop"="boutique"]'),
    "logistics & transportation": ('["office"="logistics"]', '["office"="moving_company"]', '["office"="courier"]'),
    "beauty & wellness": ('["shop"="hairdresser"]', '["shop"="beauty"]', '["leisure"="fitness_centre"]', '["healthcare"="chiropractor"]'),
    "hospitality & hotels": ('["tourism"="hotel"]', '["tourism"="motel"]', '["tourism"="guest_house"]'),
    "education & training": ('["amenity"="school"]', '["amenity"="kindergarten"]', '["amenity"="childcare"]', '["amenity"="driving_school"]'),
    "manufacturing & industrial": ('["man_made"="works"]', '["craft"="metal_construction"]', '["shop"="copyshop"]'),
}

HEALTH_KEYWORDS = {
    "health", "healthcare", "medical", "clinic", "dental", "dentist", "hospital",
    "nursing", "home care", "home health", "therapy", "chiropractic", "pharmacy",
    "doctor", "physician", "rehab", "orthodontic", "hospice", "assisted",
}

NPI_TAXONOMY_MAP = (
    (("dent", "orthodont"), ("Dentist",)),
    (("home", "senior", "hospice", "elder", "assisted", "nursing", "caregiver"), ("Home Health", "Assisted Living Facility", "Hospice Care, Community Based")),
    (("chiropract",), ("Chiropractor",)),
    (("therapy", "rehab", "physical"), ("Physical Therapist", "Clinic/Center")),
)

def resolve_industry_categories(user_input):
    raw = user_input.strip()
    low = raw.lower()
    if low in INDUSTRY_TAXONOMY:
        return list(INDUSTRY_TAXONOMY[low])
    for cat_name, sub_list in INDUSTRY_TAXONOMY.items():
        if low in cat_name or any(low in s.lower() for s in sub_list):
            return list(dict.fromkeys([raw] + list(sub_list)))
    words = [w for w in low.split() if w not in {"company", "companies", "service", "services", "business", "businesses"}]
    core = " ".join(words) if words else raw

# ==============================================================================
# 4. VALIDATION ENGINE: URL NORMALIZATION, PHONES, MX EMAILS, PARKED & SCORING
# ==============================================================================

EMAIL_RE = re.compile(r"\b[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}\b")
PHONE_TEXT_RE = re.compile(
    r"(?<!\d)(?:\+?1[-.\s]?)?\(?([2-9][0-9]{2})\)?[-.\s]?([2-9][0-9]{2})[-.\s]?([0-9]{4})\b"
)
RAW_SOCIAL_RE = re.compile(
    r"https?:\\?/\\?/(?:[a-z0-9-]+\.)?(?:facebook|fb|instagram|linkedin|twitter|x|youtube|tiktok|threads)\.(?:com|net)\\?/[A-Za-z0-9_.\-/%@\\]+",
    re.I,
)
BIO_LINK_RE = re.compile(
    r"https?:\\?/\\?/(?:www\.)?(?:linktr\.ee|beacons\.ai|bio\.link|taplink\.cc|campsite\.bio|snipfeed\.co|linkin\.bio|solo\.to|msha\.ke|lnk\.bio)\\?/[A-Za-z0-9_.\-/%@\\]+",
    re.I,
)


def host_of(url):
    if not url:
        return ""
    try:
        raw = str(url).strip()
        if not raw:
            return ""
        parsed = urlparse(raw if "//" in raw else "https://" + raw)
        h = parsed.netloc.lower().split(":")[0].strip()
        return h[4:] if h.startswith("www.") else h
    except Exception:
        return ""


def root_domain(url):
    h = host_of(url)
    if not h or "." not in h:
        return ""
    parts = h.split(".")
    if len(parts) >= 3 and parts[-2] in ("co", "com", "org", "net", "gov", "edu"):
        return ".".join(parts[-3:])
    return ".".join(parts[-2:]) if len(parts) >= 2 else h


def is_aggregator_host(url):
    h = host_of(url)
    if not h:
        return False
    return any(h == b or h.endswith("." + b) for b in AGGREGATOR_AND_DIRECTORY_DOMAINS)


def is_bio_aggregator(url):
    h = host_of(url)
    if not h:
        return False
    return any(h == b or h.endswith("." + b) for b in BIO_AGGREGATOR_HOSTS)


def is_valid_company_site(url):
    h = host_of(url)
    if not h or "." not in h:
        return False
    if h.endswith((".gov", ".edu", ".mil")):
        return False
    if is_aggregator_host(url):
        return False
    return True


def normalize_website_url(raw):
    if not raw:
        return ""
    u = str(raw).strip().split()[0].rstrip(".,;)")
    if not u:
        return ""
    if u.startswith("//"):
        u = "https:" + u
    elif "://" not in u:
        u = "https://" + u
    parsed = urlparse(u)
    if not parsed.netloc or "." not in parsed.netloc:
        return ""
    # Keep full path if it's a bio link (like linktr.ee/brand), otherwise normalize to root site
    if is_bio_aggregator(u):
        clean_path = parsed.path.rstrip("/")
        return f"{parsed.scheme}://{parsed.netloc}{clean_path}" if clean_path else ""
    return f"{parsed.scheme}://{parsed.netloc}"


def find_phones(text):
    out, seen = [], set()
    for m in phonenumbers.PhoneNumberMatcher(str(text or ""), "US"):
        n = m.number
        if n.country_code != 1 or not phonenumbers.is_valid_number(n):
            continue
        nat = str(n.national_number)
        if nat[3:6] == "555" or len(set(nat)) <= 2:
            continue
        e164 = phonenumbers.format_number(n, PNF.E164)
        if e164 not in seen:
            seen.add(e164)
            out.append((phonenumbers.format_number(n, PNF.NATIONAL), e164))
    return out


def clean_phone(raw):
    found = find_phones(raw)
    return found[0][0] if found else ""


def to_dial(raw):
    found = find_phones(raw)
    return found[0][1] if found else ""


def digits10(p):
    return re.sub(r"\D", "", str(p))[-10:]


def extract_text_phones(text):
    found = set()
    for m in PHONE_TEXT_RE.finditer(text):
        prefix_ctx = text[max(0, m.start() - 18):m.start()].lower()
        if "fax" in prefix_ctx:
            continue
        p = clean_phone(m.group(0))
        if p:
            found.add(p)
    return found


@lru_cache(maxsize=8000)
def has_mx(domain):
    dom = str(domain or "").lower().strip()
    if not dom or "." not in dom:
        return False
    try:
        dns.resolver.resolve(dom, "MX", lifetime=3)
        return True
    except (dns.resolver.NXDOMAIN, dns.resolver.NoNameservers):
        return False
    except dns.resolver.NoAnswer:
        try:
            dns.resolver.resolve(dom, "A", lifetime=3)
            return True
        except (dns.resolver.NXDOMAIN, dns.resolver.NoAnswer, dns.resolver.NoNameservers):
            return False
        except Exception:
            return None
    except Exception:
        return None


def name_tokens(s):
    return {
        t for t in re.split(r"[^a-z]+", str(s).lower())
        if len(t) >= 3 and t not in GENERIC_BUSINESS_WORDS
    }


def name_check(listing_name, site_texts, domain):
    lt = name_tokens(listing_name)
    if not lt or not site_texts:
        return "Unknown"
    st = name_tokens(" ".join(site_texts))
    dom = re.sub(r"[^a-z0-9]", "", str(domain).lower())
    if lt & st or any(len(t) >= 4 and t in dom for t in lt):
        return "Match"
    return "Mismatch"


def is_parked_page(html_text, final_url=""):
    low_url = str(final_url or "").lower()
    if any(sig in low_url for sig in ("hugedomains.com", "domainmarket.com", "sedoparking.com", "bodis.com", "afternic.com", "https://dan.com")):
        return True
    snippet = str(html_text or "")[:25000].lower()
    return any(sig in snippet for sig in PARKED_DOMAIN_SIGNATURES)


def is_live_status(status_str):
    s = str(status_str or "").strip()
    return s.startswith("Live")


def score_business(r):
    s = 0
    st = str(r.get("Website Status", ""))
    if st == "Live (Good)":
        s += 30
    elif st in ("Live (Redirect)", "Live (Slow)"):
        s += 24
    elif st == "Blocked (WAF)":
        s += 14

    srcs = [x for x in str(r.get("Phone Sources", "")).split(" + ") if x]
    s += 25 if len(srcs) >= 2 else (10 if srcs else 0)

    if r.get("Name Check") == "Match":
        s += 15
    if r.get("Email Check") == "MX OK":
        s += 10
    if any(r.get(k) for k in ("LinkedIn", "Facebook", "Instagram", "Other Socials")):
        s += 8
    if r.get("_people"):
        s += 12
    return min(s, 100)


def prep_unscanned(r):
    for k in (
        "Email", "LinkedIn", "Facebook", "Instagram", "Other Socials",
        "Alt Phone", "Email Check", "Name Check", "Website Status",
        "Site Latency (ms)", "Last Verified",
    ):
        r.setdefault(k, "")
    if not r.get("Website"):
        r["Website Status"] = "No Website"
        r["Verified"] = "Phone Only"
    else:
        r["Verified"] = "Not Scanned"
    r["Phone Sources"] = ("NPI Registry" if r.get("_people") else "Listing") if r.get("Phone") else ""
    r["Confidence Score"] = score_business(r)


# ==============================================================================
# 5. DECISION-MAKER & PERSONAL PROFILE EXTRACTOR (JSON-LD + TEAM/ABOUT PARSER)
# ==============================================================================

LEADERSHIP_TITLES = [
    "co-founder", "cofounder", "founder", "co-owner", "owner", "proprietor",
    "chief executive officer", "chief operating officer", "chief financial officer",
    "chief medical officer", "chief technology officer", "chief marketing officer",
    "ceo", "coo", "cfo", "cto", "cmo", "president", "vice president", "vp",
    "managing partner", "managing director", "executive director", "medical director",
    "clinical director", "director of nursing", "administrator", "general manager",
    "principal", "partner", "director", "broker", "manager",
]
TITLE_RE = re.compile(r"\b(" + "|".join(re.escape(t) for t in LEADERSHIP_TITLES) + r")\b", re.I)
NAME_TOKEN_RE = re.compile(r"^[A-Z][A-Za-z'\u2019.\-]{1,20}$")
CREDENTIAL_RE = re.compile(
    r",?\s+(MD|DDS|DMD|DO|RN|NP|APRN|FNP|PA-C|CPA|JD|PhD|MBA|Esq\.?|LCSW|PT|DPT|DC|OD|DPM)\b.*$"
)
NAME_PREFIX_RE = re.compile(r"^(Dr|Mr|Mrs|Ms|Miss)\.?\s+")
SINGLE_LINE_PERSON_RE = re.compile(
    r"^([A-Z][A-Za-z'\u2019.\-]+(?: [A-Z][A-Za-z'\u2019.\-]+){1,3})\s*[|,:\-\u2013\u2014]\s*(.{3,65})$"
)

NAME_STOP_WORDS = {
    "our", "team", "about", "contact", "us", "meet", "the", "and", "of", "services", "service",
    "home", "care", "read", "more", "learn", "view", "call", "now", "get", "started", "staff",
    "leadership", "management", "company", "welcome", "board", "directors", "medical", "dental",
    "health", "group", "solutions", "email", "phone", "address", "hours", "copyright", "privacy",
    "policy", "terms", "blog", "news", "careers", "join", "locations", "location", "schedule",
    "book", "appointment", "request", "free", "quote", "sign", "login", "menu", "search",
    "follow", "find", "with", "for", "in", "at", "on", "to", "a", "an", "by", "from", "who",
    "we", "are", "chief", "executive", "officer", "operating", "financial", "vice", "managing",
    "partner", "director", "owner", "founder", "co", "president", "ceo", "coo", "cfo", "cto",
    "administrator", "general", "manager", "principal", "broker", "proprietor", "clinical",
    "nursing", "all", "rights", "reserved", "inc", "llc", "ltd", "patient", "partner", "code",
    "market", "insurance", "business", "property", "branch", "office", "admin", "support",
}


def title_rank(title):
    low = str(title or "").lower()
    for i, t in enumerate(LEADERSHIP_TITLES):
        if t in low:
            return i
    return 99


def clean_person_name(s):
    s = CREDENTIAL_RE.sub("", str(s or "").strip(" ,|-:\u2022\t\r\n"))
    return NAME_PREFIX_RE.sub("", s).strip()


def is_valid_person_name(s):
    if not s or len(s) > 42 or "@" in s or any(ch.isdigit() for ch in s):
        return False
    toks = s.split()
    if not 2 <= len(toks) <= 4:
        return False
    return all(NAME_TOKEN_RE.match(t) and t.lower().strip(".") not in NAME_STOP_WORDS for t in toks)


def is_leadership_title(line):
    return (
        len(line) <= 75
        and len(line.split()) <= 9
        and not line.endswith(".")
        and "@" not in line
        and bool(TITLE_RE.search(line))
    )

# ==============================================================================
# 6. REAL-TIME LIVE WEBSITE AUDITOR & DEEP SOCIAL PROFILE EXTRACTOR
# ==============================================================================

_THREAD_LOCAL = threading.local()


def get_http_session():
    sess = getattr(_THREAD_LOCAL, "session", None)
    if sess is None:
        sess = requests.Session()
        adapter = requests.adapters.HTTPAdapter(pool_connections=32, pool_maxsize=64, max_retries=0)
        sess.mount("http://", adapter)
        sess.mount("https://", adapter)
        _THREAD_LOCAL.session = sess
    return sess


def audit_website_design_and_health(html_text, final_url, latency_ms, used_https, ssl_ok):
    """
    Real-time audit of a live website's technical health, SSL, and design modernity.
    Returns a clear status badge:
      - Live (Good - Modern)
      - Live (Outdated Design)
      - Live (No HTTPS / SSL Issue)
      - Live (Slow)
      - Live (Redirect)
      - Parked / For Sale
    """
    if is_parked_page(html_text, final_url):
        return "Parked / For Sale"

    low = str(html_text or "")[:120000].lower()
    issues = list()

    if not used_https or not str(final_url).lower().startswith("https://"):
        issues.append("No HTTPS")
    elif not ssl_ok:
        issues.append("SSL Warning")

    has_viewport = 'name="viewport"' in low or "name='viewport'" in low
    has_old_tags = any(tag in low for tag in ("<frameset", "<marquee", "<blink", "shockwave-flash", "macromedia.com", "frontpage"))
    old_years = re.findall(r"(?:copyright|©|&copy;)\s*(?:19\d\d|200\d|201[0-7])\b", low)
    if (not has_viewport and len(low) > 1500) or has_old_tags or old_years:
        issues.append("Outdated Design")

    if latency_ms > 3500:
        issues.append("Slow")

    if not issues:
        return "Live (Good)"
    return f"Live ({', '.join(issues[:2])})"


def probe_url_live(url, timeout=8):
    raw = str(url or "").strip()
    if not raw:
        return "No Website", "", "", 0, None

    if raw.startswith("//"):
        raw = "https:" + raw
    elif "://" not in raw:
        raw = "https://" + raw

    parsed = urlparse(raw)
    alt_scheme = "http" if parsed.scheme == "https" else "https"
    alt_url = f"{alt_scheme}://{parsed.netloc}{parsed.path or ''}"
    candidates = (raw, alt_url) if alt_url != raw else (raw,)

    sess = get_http_session()
    last_code = None
    last_latency = 0
    ssl_failed = False

    for target in candidates:
        for verify_ssl in (True, False):
            if not verify_ssl and not ssl_failed:
                continue
            t0 = time.perf_counter()
            try:
                resp = sess.get(
                    target,
                    headers=get_headers(),
                    timeout=timeout,
                    allow_redirects=True,
                    verify=verify_ssl,
                )
                latency_ms = int((time.perf_counter() - t0) * 1000)
                last_code = resp.status_code
                last_latency = latency_ms
                final_u = resp.url or target
                ctype = resp.headers.get("Content-Type", "").lower()

                if resp.status_code == 200:
                    body = resp.text[:650000] if ("text/html" in ctype or not ctype) else ""
                    if is_aggregator_host(final_u) and not is_bio_aggregator(final_u) and not is_aggregator_host(target):
                        return "Redirected (Directory)", final_u, body, latency_ms, 200
                    status = audit_website_design_and_health(
                        body,
                        final_u,
                        latency_ms,
                        used_https=final_u.lower().startswith("https://"),
                        ssl_ok=verify_ssl,
                    )
                    return status, final_u, body, latency_ms, 200

                if resp.status_code in BLOCK_HTTP_CODES:
                    return "Blocked (WAF)", final_u, "", latency_ms, resp.status_code

                if resp.status_code >= 400:
                    last_code = resp.status_code
                    break
            except requests.exceptions.SSLError:
                ssl_failed = True
                last_latency = int((time.perf_counter() - t0) * 1000)
                continue
            except (requests.exceptions.Timeout, requests.exceptions.ConnectionError):
                last_latency = int((time.perf_counter() - t0) * 1000)
                break
            except Exception:
                break

    if last_code is not None and last_code >= 400:
        return f"Broken (HTTP {last_code})", raw, "", last_latency, last_code
    if ssl_failed:
        return "Broken (SSL Error)", raw, "", last_latency, None
    return "Unreachable", raw, "", last_latency, None


def safe_enrich_business(biz, deep_social_search=True):
    try:
        return enrich_single_business(biz, deep_social_search=deep_social_search)
    except Exception as exc:
        for k in ("Email", "LinkedIn", "Facebook", "Instagram", "Other Socials"):
            biz.setdefault(k, "")
        biz["Website Status"] = f"Audit Error ({type(exc).__name__})" if biz.get("Website") else "No Website"
        biz["Verified"] = "Contact Only"
        biz["Last Verified"] = datetime.utcnow().strftime("%Y-%m-%d")
        biz["Confidence Score"] = score_business(biz)
        return biz


def classify_social_url(url):
    h = host_of(url)
    if not h:
        return ""
    if h.endswith("linkedin.com"):
        return "li"
    if h.endswith("facebook.com") or h == "fb.com":
        return "fb"
    if h.endswith("instagram.com"):
        return "ig"
    if h.endswith("threads.net"):
        return "th"
    if h in ("x.com", "twitter.com"):
        return "x"
    if h.endswith("youtube.com") or h == "youtu.be":
        return "yt"
    if h.endswith("tiktok.com"):
        return "tt"
    return ""


def normalize_social_url(href, kind):
    if not href:
        return ""
    raw = html.unescape(str(href)).strip()
    low = raw.lower()
    if any(b in low for b in BAD_SOCIAL_SUBSTRINGS):
        return ""

    if "https://facebook.com" in low or "https://facebook.com" in low:
        qs = parse_qs(urlparse(raw).query)
        if qs.get("u"):
            raw = unquote(qs["u"][0])
            low = raw.lower()

    clean = raw.split("?")[0].split("#")[0].replace("\\/", "/").rstrip("/")
    if clean.startswith("//"):
        clean = "https:" + clean
    elif not clean.startswith(("http://", "https://")):
        clean = "https://" + clean

    parsed = urlparse(clean)
    segs = [s for s in parsed.path.split("/") if s]
    if not segs:
        return ""
    first = segs[0].lower()

    if kind == "li":
        if first in ("company", "school", "showcase") and len(segs) > 1:
            return f"https://linkedin.com{first}/{segs[1]}"
        if first == "in" and len(segs) > 1:
            return f"https://linkedin.com{segs[1]}"
        return ""

    if kind in ("fb", "ig", "x", "tt"):
        if first in BAD_SOCIAL_FIRST_SEGMENTS or len(first) <= 1:
            return ""
        if kind == "fb" and first == "pages" and len(segs) >= 3:
            return f"https://facebook.com{segs[1]}/{segs[2]}"
        if kind == "fb" and first == "p" and len(segs) >= 2:
            return f"https://facebook.com{segs[1]}"
        if kind == "fb" and first == "people" and len(segs) >= 3:
            return f"https://facebook.com{segs[1]}/{segs[2]}"
        domain_map = {
            "fb": "https://facebook.com",
            "ig": "https://instagram.com",
            "x": "https://x.com",
            "tt": "https://tiktok.com",
        }
        return f"{domain_map[kind]}/{segs[0]}"

    if kind == "th":
        handle = segs[0]
        if handle.lstrip("@").lower() in BAD_SOCIAL_FIRST_SEGMENTS:
            return ""
        if not handle.startswith("@"):
            handle = "@" + handle
        return f"https://threads.net{handle}"

    if kind == "yt":
        if first.startswith("@") or (first in ("c", "channel", "user") and len(segs) > 1):
            return clean
        return ""

    return ""


def collect_social_candidate(url, cands, allow_personal_li=False):
    kind = classify_social_url(url)
    if not kind:
        return
    norm = normalize_social_url(url, kind)
    if not norm:
        return
    if kind == "li" and "/in/" in norm.lower() and not allow_personal_li:
        return
    target_bucket = "li_personal" if (kind == "li" and "/in/" in norm.lower()) else kind
    if norm.lower() not in {x.lower() for x in cands[target_bucket]}:
        cands[target_bucket].append(norm)


def extract_ld_org_metadata(soup):
    phones, names, same_as = [], [], []

    def walk(o):
        if isinstance(o, list):
            for x in o:
                walk(x)
        elif isinstance(o, dict):
            t = o.get("@type")
            t_list = t if isinstance(t, list) else [t]
            if "Person" not in t_list:
                if o.get("telephone"):
                    phones.append(str(o["telephone"]))
                if isinstance(o.get("name"), str):
                    names.append(o["name"])
                s = o.get("sameAs")
                for v in (s if isinstance(s, list) else [s]):
                    if isinstance(v, str):
                        same_as.append(v)
            for v in o.values():
                if isinstance(v, (dict, list)):
                    walk(v)

    for sc in soup.find_all("script", type="application/ld+json"):
        try:
            walk(json.loads(sc.string or sc.get_text() or ""))
        except Exception:
            continue
    return phones, names, same_as


def scrape_bio_aggregator_links(bio_url, cands):
    """Follows Linktree / Beacons / Taplink pages to harvest all connected social profiles."""
    try:
        sess = get_http_session()
        r = sess.get(bio_url, headers=get_headers(), timeout=6, allow_redirects=True)
        if r.status_code != 200 or "text/html" not in r.headers.get("Content-Type", "").lower():
            return
        ht = r.text[:350000]
        sp = BeautifulSoup(ht, "html.parser")
        for a in sp.find_all("a", href=True):
            collect_social_candidate(a["href"], cands, allow_personal_li=True)
        for m in RAW_SOCIAL_RE.findall(ht)[:50]:
            collect_social_candidate(m.replace("\\/", "/").rstrip(".,;)\"'\\"), cands, allow_personal_li=True)
    except Exception:
        pass


def social_match_score(url, core_dom, name_toks):
    path = urlparse(url).path.lower()
    slug = re.sub(r"[^a-z0-9]", "", path)
    pts = 0
    if len(core_dom) >= 4 and (core_dom in slug or (len(slug) >= 4 and slug in core_dom)):
        pts += 4
    pts += sum(2 for t in name_toks if t in slug)
    if "/company/" in path:
        pts += 2
    return pts


def pick_best_social(urls, core_dom, name_toks):
    if not urls:
        return ""
    return sorted(urls, key=lambda u: (-social_match_score(u, core_dom, name_toks), len(u)))[0]


# ==============================================================================
# 7. AUTOMATED COMPANY & PERSONAL SOCIAL PROFILE RESOLVER (DDGS + SERPER)
# ==============================================================================

_SEARCH_SEMAPHORE = threading.Semaphore(6)


def web_dork_search(query, max_results=8):
    key = get_serper_key()

# ==============================================================================
# 8. UNIFIED BUSINESS ENRICHMENT PIPELINE (WEBSITE + SOCIALS + PEOPLE)
# ==============================================================================

def _person_dedup_key(p):
    return re.sub(r"[^a-z]", "", str(p.get("name", "")).lower())


def _merge_person_records(old, new):
    for f in ("email", "linkedin", "facebook", "instagram", "threads", "phone", "phone_source"):
        old[f] = old.get(f) or new.get(f, "")
    if new.get("source") and new["source"] not in old.get("source", ""):
        old["source"] = f"{old.get('source', '')} + {new['source']}".strip(" +")
    old["confidence"] = min(100, max(old.get("confidence", 50), new.get("confidence", 50)) + 10)


def enrich_single_business(biz, deep_social_search=True):
    raw_site = str(biz.get("Website", "") or "").strip()
    name = str(biz.get("Business Name", "") or "").strip()
    location = str(biz.get("Location", "") or "").strip()

    bio_urls_to_scan = list()
    if raw_site and is_bio_aggregator(raw_site):
        bio_urls_to_scan.append(raw_site)
        u = ""
    elif raw_site and is_aggregator_host(raw_site):
        u = ""
    else:
        u = normalize_website_url(raw_site)

    phone_candidates = {}

    def add_phone(raw_p, src, weight):
        p = clean_phone(raw_p)
        if p:
            entry = phone_candidates.setdefault(p, [0, set()])
            entry[0] += weight
            entry[1].add(src)

    existing_srcs = [s for s in str(biz.get("Phone Sources", "") or "").split(" + ") if s and s != "Website"]
    for i, raw_p in enumerate(str(biz.get("Phone", "") or "").split(", ")):
        if i == 0:
            for s in (existing_srcs or ["Listing"]):
                add_phone(raw_p, s, 3)
        else:
            add_phone(raw_p, "Listing", 3)
    add_phone(biz.get("_npi_phone", ""), "NPI Registry", 3)

    emails_found = {e.lower().strip() for e in str(biz.get("Email", "") or "").split(", ") if e.strip()}
    social_cands = {
        "li": list(),
        "li_personal": list(),
        "fb": list(),
        "ig": list(),
        "th": list(),
        "x": list(),
        "yt": list(),
        "tt": list(),
    }

    for col in ("LinkedIn", "Facebook", "Instagram", "Other Socials"):
        for val in str(biz.get(col) or "").split(", "):
            if val.strip():
                collect_social_candidate(val.strip(), social_cands, allow_personal_li=True)

    people_map = {}
    for p in biz.get("_people") or list():
        pk = _person_dedup_key(p)
        if pk:
            people_map[pk] = dict(p)

    reached = False
    site_names = list()
    dom = host_of(u) if u else ""

    if u:
        status_label, final_u, home_html, latency_ms, _ = probe_url_live(u, timeout=8)
        biz["Website Status"] = status_label
        biz["Site Latency (ms)"] = latency_ms

        if is_live_status(status_label) and home_html:
            reached = True
            base_url = final_u or u
            dom = host_of(base_url) or dom
            pages_to_scan = (
                (base_url, home_html),
                (urljoin(base_url, "/about"), None),
                (urljoin(base_url, "/about-us"), None),
                (urljoin(base_url, "/team"), None),
                (urljoin(base_url, "/our-team"), None),
                (urljoin(base_url, "/contact"), None),
                (urljoin(base_url, "/contact-us"), None),
            )
            sess = get_http_session()
            seen_page_urls = set()

            for idx, (pg_url, preloaded_html) in enumerate(pages_to_scan):
                norm_pg = pg_url.rstrip("/").lower()
                if norm_pg in seen_page_urls:
                    continue
                seen_page_urls.add(norm_pg)

                ht = preloaded_html
                if ht is None:
                    try:
                        r = sess.get(pg_url, headers=get_headers(base_url), timeout=5, allow_redirects=True, verify=False)
                        if r.status_code != 200 or "text/html" not in r.headers.get("Content-Type", "").lower():
                            continue
                        ht = r.text[:550000]
                    except Exception:
                        continue

                sp = BeautifulSoup(ht, "html.parser")
                ld_phones, ld_names, same_as = extract_ld_org_metadata(sp)
                for raw_p in ld_phones:
                    add_phone(raw_p, "Website", 3)
                for s_url in same_as:
                    if is_bio_aggregator(s_url):
                        bio_urls_to_scan.append(s_url)
                    else:
                        collect_social_candidate(s_url, social_cands, allow_personal_li=True)

                if idx == 0:
                    site_names.extend(ld_names[:5])
                    if sp.title and sp.title.string:
                        site_names.append(sp.title.string)
                    og = sp.find("meta", property="og:site_name")
                    if og and og.get("content"):
                        site_names.append(og["content"])

                for a in sp.find_all("a", href=True):
                    hr = a["href"].strip()
                    lw = hr.lower()
                    if lw.startswith("mailto:"):
                        e = lw.replace("mailto:", "").split("?")[0].strip()
                        if EMAIL_RE.fullmatch(e) and not any(b in e for b in BAD_EMAIL_SUBSTRINGS):
                            emails_found.add(e)
                    elif lw.startswith("tel:"):
                        add_phone(hr, "Website", 2)
                    elif is_bio_aggregator(hr):
                        bio_urls_to_scan.append(hr)
                    else:
                        collect_social_candidate(hr, social_cands, allow_personal_li=True)

                for m in list(dict.fromkeys(RAW_SOCIAL_RE.findall(ht)))[:70]:
                    collect_social_candidate(m.replace("\\/", "/").rstrip(".,;)\"'\\"), social_cands, allow_personal_li=True)

                for bm in list(dict.fromkeys(BIO_LINK_RE.findall(ht)))[:5]:
                    bio_urls_to_scan.append(bm.replace("\\/", "/").rstrip(".,;)\"'\\"))

                for e in EMAIL_RE.findall(ht):
                    el = e.lower()
                    if not any(b in el for b in BAD_EMAIL_SUBSTRINGS):
                        emails_found.add(el)

                for p in extract_text_phones(sp.get_text(" ")[:200000]):
                    add_phone(p, "Website", 1)

                for person in extract_people_from_soup(sp, pg_url):
                    pk = _person_dedup_key(person)
                    if not pk:
                        continue
                    if pk in people_map:
                        _merge_person_records(people_map[pk], person)
                    else:
                        people_map[pk] = person

                if emails_found and any(social_cands[k] for k in ("li", "fb", "ig")) and people_map and phone_candidates:
                    break
    else:
        biz["Website Status"] = "Bio Link Only" if bio_urls_to_scan else "No Website"
        biz["Site Latency (ms)"] = ""

    for b_url in list(dict.fromkeys(bio_urls_to_scan))[:2]:
        scrape_bio_aggregator_links(b_url, social_cands)

    core_dom = re.sub(r"[^a-z0-9]", "", dom.split(".")[0]) if dom else ""
    toks = name_tokens(name)

    if deep_social_search and not (social_cands["li"] and social_cands["fb"] and social_cands["ig"]):
        resolve_company_socials_via_search(name, location, dom, social_cands)

    if deep_social_search and not people_map:
        for found_p in discover_founder_when_missing(name, location, dom):
            pk = _person_dedup_key(found_p)
            if pk:
                people_map[pk] = found_p

    sorted_people = sorted(people_map.values(), key=lambda x: (title_rank(x.get("title", "")), -x.get("confidence", 50)))[:6]
    if deep_social_search and sorted_people:
        lead_person = sorted_people[0]
        if not (lead_person.get("linkedin") and (lead_person.get("instagram") or lead_person.get("facebook"))):
            p_socials = resolve_person_socials_via_search(lead_person["name"], name, location)
            for sk in ("linkedin", "instagram", "facebook", "threads"):
                if not lead_person.get(sk) and p_socials.get(sk):
                    lead_person[sk] = p_socials[sk]
            if "Social Search" not in lead_person.get("source", ""):
                lead_person["source"] = f"{lead_person.get('source', '')} + Social Search".strip(" +")
            lead_person["confidence"] = min(100, lead_person.get("confidence", 60) + 10)

    best_li = pick_best_social(social_cands["li"], core_dom, toks)
    if not best_li and social_cands["li_personal"]:
        best_li = social_cands["li_personal"][0]

    best_fb = pick_best_social(social_cands["fb"], core_dom, toks)
    best_ig = pick_best_social(social_cands["ig"], core_dom, toks)
    best_th = pick_best_social(social_cands["th"], core_dom, toks)
    best_x = pick_best_social(social_cands["x"], core_dom, toks)
    best_yt = pick_best_social(social_cands["yt"], core_dom, toks)
    best_tt = pick_best_social(social_cands["tt"], core_dom, toks)

    other_list = [x for x in (best_th, best_x, best_yt, best_tt) if x]
    biz["LinkedIn"] = best_li
    biz["Facebook"] = best_fb
    biz["Instagram"] = best_ig
    biz["Other Socials"] = ", ".join(other_list)

    person_phones = {p.get("phone") for p in sorted_people if p.get("phone")}
    for num in list(phone_candidates):
        if phone_candidates[num][1] == {"Website"} and num in person_phones and len(phone_candidates) > 1:
            del phone_candidates[num]

    ranked_phones = sorted(phone_candidates.items(), key=lambda kv: (-len(kv[1][1]), -kv[1][0]))
    biz["Phone"] = ranked_phones[0][0] if ranked_phones else ""
    biz["Phone Sources"] = " + ".join(sorted(ranked_phones[0][1][1])) if ranked_phones else ""

# ==============================================================================
# 9. MULTI-SOURCE HIGH-VOLUME DISCOVERY ENGINE (OVERTURE + OSM + WEB + NPI)
# ==============================================================================

LISTICLE_PREFIX_RE = re.compile(r"^(best|top)\b|\bnear me\b|\bdirectory\b|\blist of\b", re.I)
LISTICLE_NUM_RE = re.compile(r"^\d+\s+.+\s(in|near)\s+[A-Z]")

INDUSTRY_STOP_WORDS = {
    "company", "companies", "service", "services", "business", "businesses",
    "agency", "and", "the", "inc", "practice", "firm", "provider", "providers", "center",
}

def is_listicle_title(name):
    s = str(name or "").strip()
    return bool(LISTICLE_PREFIX_RE.search(s) or LISTICLE_NUM_RE.search(s))

def resolve_location_grid(loc_input):
    raw = str(loc_input or "").strip()
    low = raw.lower()
    if low in STATE_HUBS:
        code, hubs = STATE_HUBS[low]
        return True, code, list(hubs)
    for _, (code, hubs) in STATE_HUBS.items():
        if low == code.lower():
            return True, code, list(hubs)
    parts = [x.strip() for x in raw.split(",")]
    st_code = parts[1].upper() if len(parts) == 2 and len(parts[1]) == 2 else ""
    city = parts[0]
    suf = f", {st_code}" if st_code else ""
    sub_grid = [
        raw,
        f"North {city}{suf}",
        f"South {city}{suf}",
        f"East {city}{suf}",
        f"West {city}{suf}",
        f"Downtown {city}{suf}",
        f"Midtown {city}{suf}",
        f"Central {city}{suf}",
    ]
    return False, st_code, sub_grid

def _word_hits_category(w, tokens):
    if w in tokens or w + "s" in tokens or w.rstrip("s") in tokens:
        return True
    return len(w) >= 5 and any(len(t) >= 5 and t[:5] == w[:5] for t in tokens)

def get_overture_stems(industry):
    key = industry.lower().strip()
    if key in INDUSTRY_STEMS:
        return list(INDUSTRY_STEMS[key]), False
    words = [w for w in re.split(r"[^a-z0-9]+", key) if len(w) > 2 and w not in INDUSTRY_STOP_WORDS]
    best, best_n = None, 0
    for cat in INDUSTRY_STEMS:
        tokens = set(re.split(r"[^a-z0-9]+", cat))
        n = sum(1 for w in words if _word_hits_category(w, tokens))
        if n > best_n:
            best, best_n = cat, n
    if best and words and best_n == len(words):
        return list(INDUSTRY_STEMS[best]), False
    stems = ["_".join(words)] + (words if len(words) == 1 else list())
    stems = [s for s in dict.fromkeys(stems) if s]
    if not stems:
        stems = [re.sub(r"[^a-z0-9]+", "_", key).strip("_")]
    return stems, True

def _connect_duckdb():
    con = duckdb.connect()
    con.execute(f"SET memory_limit='{os.environ.get('DUCKDB_MEM', '650MB')}'")
    con.execute("SET threads=4")
    con.execute("INSTALL httpfs")
    con.execute("LOAD httpfs")
    con.execute("SET s3_region='us-west-2'")
    return con

def _pick_overture_source(con):
    try:
        con.execute("INSTALL spatial")
        con.execute("LOAD spatial")
        con.execute(f"ATTACH '{OVERTURE_STAC_URL}' AS overture (READ_ONLY)")
        con.execute("SELECT 1 FROM overture.place LIMIT 1")
        return "overture.place"
    except Exception:
        path = f"s3://overturemaps-us-west-2/release/{FALLBACK_RELEASE}/theme=places/type=place/*"
        return f"read_parquet('{path}', hive_partitioning=1)"

def _split_overture_socials(urls):
    s = {"LinkedIn": "", "Facebook": "", "Instagram": "", "Other Socials": ""}
    other = list()
    for u in urls or list():
        kind = classify_social_url(u)
        if not kind:
            continue
        norm = normalize_social_url(u, kind)
        if not norm:
            continue
        if kind == "li":
            s["LinkedIn"] = s["LinkedIn"] or norm
        elif kind == "fb":
            s["Facebook"] = s["Facebook"] or norm
        elif kind == "ig":
            s["Instagram"] = s["Instagram"] or norm
        else:
            other.append(norm)
    s["Other Socials"] = ", ".join(dict.fromkeys(other))[:250]
    return s

def fetch_overture_places(industry, state_code, city="", limit=25000):
    code = (state_code or "").upper()
    if code not in STATE_BBOX:
        return list()
    x0, y0, x1, y1 = STATE_BBOX[code]
    stems, custom = get_overture_stems(industry)
    con = _connect_duckdb()
    src = _pick_overture_source(con)
    cols = {r[0] for r in con.execute(f"DESCRIBE SELECT * FROM {src} LIMIT 0").fetchall()}
    cat_col = "taxonomy.primary" if "taxonomy" in cols else "categories.primary"
    emails_col = "emails" if "emails" in cols else "NULL::VARCHAR[]"
    socials_col = "socials" if "socials" in cols else "NULL::VARCHAR[]"

    fresh_sql = ""
    if "operating_status" in cols:
        fresh_sql += "AND coalesce(operating_status, 'open') = 'open' "
    if "confidence" in cols:
        fresh_sql += "AND coalesce(confidence, 1) >= 0.35"

    conds = list()
    for s in stems:
        s_clean = re.sub(r"[^a-z0-9_]", "", s.lower())
        if not s_clean:
            continue
        c = f"{cat_col} ILIKE '%{s_clean}%'"
        if custom:
            c += f" OR names.primary ILIKE '%{s_clean.replace('_', ' ')}%'"
        conds.append(f"({c})")

    if not conds:
        con.close()
        return list()

    params = list()
    city_sql = ""
    if city:
        city_sql = "AND addresses[1].locality ILIKE ?"
        params.append(city.strip())

    sql = (
        f"SELECT names.primary, websites, phones, {emails_col}, {socials_col}, "
        f"addresses[1].freeform, addresses[1].locality, "
        f"addresses[1].region, addresses[1].postcode "
        f"FROM {src} "
        f"WHERE bbox.xmin BETWEEN {x0 - 0.25} AND {x1 + 0.25} "
        f"AND bbox.ymin BETWEEN {y0 - 0.25} AND {y1 + 0.25} "
        f"AND addresses[1].country = 'US' "
        f"AND addresses[1].region IN ('{code}', 'US-{code}') "
        f"{city_sql} {fresh_sql} "
        f"AND ({' OR '.join(conds)}) "
        f"AND (coalesce(len(websites), 0) > 0 OR coalesce(len(phones), 0) > 0) "
        f"LIMIT {int(limit)}"
    )
    rows = con.execute(sql, params).fetchall()
    con.close()

    out = list()
    for name, webs, phs, ems, socs, free, loc, reg, zp in rows:
        if not name:
            continue
        phone = ""
        for p in phs or list():
            phone = clean_phone(p)
            if phone:
                break
        valid_site = ""
        for w in webs or list():
            if is_valid_company_site(w):
                valid_site = normalize_website_url(w)
                break
        region = (reg or "").replace("US-", "")
        rec = {
            "Business Name": name.strip(),
            "Website": valid_site,
            "Phone": phone,
            "Email": (ems[0].lower().strip() if ems and ems[0] else ""),
            "Location": ", ".join(x for x in (free, loc, f"{region} {zp or ''}".strip()) if x),
            "Source": "Overture",
        }
        rec.update(_split_overture_socials(socs))
        out.append(rec)
    return out
def fetch_osm_overpass_places(industry, state_code, city="", errs=None):
    code = (state_code or "").upper()
    if code not in STATE_BBOX:
        return list()
    key = industry.lower().strip()
    tag_filters = OSM_TAG_FILTERS.get(key)
    if not tag_filters:
        for cat_k, tags in OSM_TAG_FILTERS.items():
            if key in cat_k or any(w in cat_k for w in key.split() if len(w) > 3):
                tag_filters = tags
                break
    if not tag_filters:
        return list()

    x0, y0, x1, y1 = STATE_BBOX[code]
    bbox_str = f"{y0:.3f},{x0:.3f},{y1:.3f},{x1:.3f}"

    union_parts = list()
    for tf in tag_filters[:6]:
        union_parts.append(f"node{tf}({bbox_str});")
        union_parts.append(f"way{tf}({bbox_str});")

    ql = f"[out:json][timeout:25];({''.join(union_parts)});out center tags 3000;"
    for ep in OVERPASS_ENDPOINTS:
        try:
            r = requests.post(ep, data={"data": ql}, headers=get_headers(), timeout=22)
            if r.status_code != 200:
                continue
            elements = r.json().get("elements", list())
            out = list()
            for el in elements:
                tags = el.get("tags", {})
                bname = str(tags.get("name", "")).strip()
                if not bname:
                    continue
                if city and city.lower() not in str(tags.get("addr:city", "")).lower():
                    continue
                raw_web = tags.get("website") or tags.get("contact:website") or tags.get("url") or ""
                raw_phone = tags.get("phone") or tags.get("contact:phone") or ""
                web = normalize_website_url(raw_web) if is_valid_company_site(raw_web) else ""
                phone = clean_phone(raw_phone)
                if not web and not phone:
                    continue
                addr_parts = (
                    " ".join(x for x in (tags.get("addr:housenumber", ""), tags.get("addr:street", "")) if x).strip(),
                    tags.get("addr:city", "") or city,
                    f"{tags.get('addr:state', code)} {tags.get('addr:postcode', '')}".strip(),
                )
                rec = {
                    "Business Name": bname,
                    "Website": web,
                    "Phone": phone,
                    "Email": str(tags.get("email") or tags.get("contact:email") or "").lower().strip(),
                    "LinkedIn": normalize_social_url(tags.get("contact:linkedin", ""), "li"),
                    "Facebook": normalize_social_url(tags.get("contact:facebook") or tags.get("facebook", ""), "fb"),
                    "Instagram": normalize_social_url(tags.get("contact:instagram") or tags.get("instagram", ""), "ig"),
                    "Other Socials": "",
                    "Location": ", ".join(x for x in addr_parts if x),
                    "Source": "OpenStreetMap",
                }
                out.append(rec)
            return out
        except Exception:
            continue
    return list()

def _ddg_discovery_query(q, city_label, errs):
    out = list()
    try:
        time.sleep(random.uniform(0.15, 0.45))
        with DDGS() as d:
            for r in d.text(q, region="us-en", backend="auto", max_results=30):
                href = r.get("href", "")
                raw_title = r.get("title", "")
                title_clean = re.split(r"[|\-\u2013\u2014:]", raw_title)[0].strip()
                if href and is_valid_company_site(href) and not is_listicle_title(title_clean):
                    out.append({
                        "Business Name": title_clean if 2 < len(title_clean) < 70 else root_domain(href),
                        "Website": normalize_website_url(href),
                        "Phone": clean_phone(r.get("body", "")),
                        "Location": city_label,
                    })
    except Exception as e:
        errs.append(f"DDGS: {type(e).__name__}")
    return out

def _serper_discovery_query(q, city_label, deep_places, serper_key, errs):
    out = list()
    hdrs = {"X-API-KEY": serper_key, "Content-Type": "application/json"}
    r = requests.post(WEB_SEARCH_URL, headers=hdrs, json={"q": q, "gl": "us", "hl": "en", "num": 20}, timeout=10)
    if r.status_code != 200:
        errs.append(f"Serper HTTP {r.status_code}")
        return None
    for it in r.json().get("organic", list()):
        lk = it.get("link", "")
        tt = re.split(r"[|\-\u2013\u2014:]", it.get("title", ""))[0].strip()
        if lk and is_valid_company_site(lk) and not is_listicle_title(tt):
            out.append({
                "Business Name": tt if 2 < len(tt) < 70 else root_domain(lk),
                "Website": normalize_website_url(lk),
                "Phone": clean_phone(it.get("snippet", "")),
                "Location": city_label,
            })
    pages_to_fetch = (1, 2) if deep_places else (1,)
    for pg in pages_to_fetch:
        payload = {"q": q, "gl": "us", "hl": "en"}
        if pg > 1:
            payload["page"] = pg
        rm = requests.post(MAP_SEARCH_URL, headers=hdrs, json=payload, timeout=10).json()
        for it in rm.get("places", list()):
            ws = it.get("website", "")
            bname = it.get("title", "").strip()
            if not bname:
                continue
            valid_ws = normalize_website_url(ws) if (ws and is_valid_company_site(ws)) else ""
            out.append({
                "Business Name": bname,
                "Website": valid_ws,
                "Phone": clean_phone(it.get("phoneNumber", "")),
                "Location": it.get("address") or city_label,
            })
    return out

def _web_discovery_worker(q, city_label, deep_places, errs):
    skey = get_serper_key()
    if skey:
        try:
            res = _serper_discovery_query(q, city_label, deep_places, skey, errs)
            if res is not None:
                return res
        except Exception as e:
            errs.append(f"Serper: {type(e).__name__}")
    return _ddg_discovery_query(q, city_label, errs)

def _tidy_npi_name(s):
    return " ".join(w if (w.isupper() and len(w) <= 3) else w.capitalize() for w in str(s).split())

def _npi_single_query(tax, city, state_code, errs):
    out = list()
    params = {"version": "2.1", "enumeration_type": "NPI-2", "taxonomy_description": tax, "city": city, "limit": 200}
    if state_code:
        params["state"] = state_code
    try:
        data = requests.get(NPI_API_URL, params=params, headers=get_headers(), timeout=12).json()
    except Exception as e:
        errs.append(f"NPI: {type(e).__name__}")
        return out
    for it in data.get("results", list()):
        b = it.get("basic", {})
        org = str(b.get("organization_name", "")).strip()
        if not org:
            continue
        addrs = it.get("addresses", list())
        ad = next((a for a in addrs if a.get("address_purpose") == "LOCATION"), addrs[0] if addrs else {})
        zip5 = str(ad.get("postal_code", ""))[:5]
        loc_parts = (ad.get("address_1", ""), ad.get("city", ""), f"{ad.get('state', '')} {zip5}".strip())
        loc = ", ".join(x for x in loc_parts if x) or city
        people = list()
        auth_name = f"{b.get('authorized_official_first_name', '')} {b.get('authorized_official_last_name', '')}".strip()
        if auth_name:
            people.append({
                "name": _tidy_npi_name(auth_name),
                "title": _tidy_npi_name(b.get("authorized_official_title_or_position", "")),
                "email": "",
                "linkedin": "",
                "facebook": "",
                "instagram": "",
                "threads": "",
                "phone": clean_phone(b.get("authorized_official_telephone_number", "")),
                "phone_source": "NPI Registry",
                "source": "NPI Registry",
                "source_url": f"https://hhs.gov{it.get('number', '')}",
                "confidence": 85,
            })
        out.append({
            "Business Name": org.title(),
            "Website": "",
            "Phone": clean_phone(ad.get("telephone_number", "")),
            "Location": loc,
            "_people": people,
        })
    return out

def fetch_npi_registry_supplement(industry, state_code, cities, errs):
    low = industry.lower()
    if not any(k in low for k in HEALTH_KEYWORDS):
        return list()
    taxes = ("Clinic/Center", "General Acute Care Hospital")
    for keys, vals in NPI_TAXONOMY_MAP:
        if any(k in low for k in keys):
            taxes = vals
            break
    clean_cities = [
        c.split(",")[0].strip()
        for c in cities
        if not c.startswith(("North ", "South ", "East ", "West ", "Downtown ", "Midtown ", "Central "))
    ][:10]
    jobs = [(t, c) for c in clean_cities for t in taxes][:18]
    out = list()
    with ThreadPoolExecutor(max_workers=6) as pool:
        for res in pool.map(lambda j: _npi_single_query(j[0], j[1], state_code, errs), jobs):
            out.extend(res)
    return out

def merge_npi_officials_into_businesses(dedup_map):
    npi_by_phone = {}
    for it in dedup_map.values():
        if it.get("_people") and not it["Website"] and it.get("Phone"):
            npi_by_phone[digits10(it["Phone"])] = it
    merged_ids = set()
    for it in dedup_map.values():
        if not it["Website"] or not it.get("Phone"):
            continue
        match = npi_by_phone.get(digits10(it["Phone"]))
        if match and id(match) not in merged_ids and (name_tokens(it["Business Name"]) & name_tokens(match["Business Name"])):
            it["_people"] = list(it.get("_people", list())) + match["_people"]
            it["_npi_phone"] = match["Phone"]
            merged_ids.add(id(match))
    return {k: v for k, v in dedup_map.items() if id(v) not in merged_ids}

def run_full_discovery(industry, location, deep_places=True, max_grid_cities=16):
    is_state, state_code, cities = resolve_location_grid(location)
    categories = resolve_industry_categories(industry)

    q_pairs = list()
    limit_cities = cities[:max_grid_cities] if deep_places else cities[:10]
    for i, city_lbl in enumerate(limit_cities):
        cat_term = categories[i % len(categories)]
        q_pairs.append((f"{cat_term} in {city_lbl}", city_lbl))
        if deep_places and i < 6:
            alt_cat = categories[(i + 1) % len(categories)]
            if alt_cat != cat_term:
                q_pairs.append((f"{alt_cat} in {city_lbl}", city_lbl))

    city_filter = "" if is_state else location.split(",")[0].strip()
    errs, raw = list(), list()

    def _overture_job():
        try:
            rows = fetch_overture_places(industry, state_code, city_filter, limit=25000)
            for r in rows:
                if r["Website"] and not is_valid_company_site(r["Website"]):
                    r["Website"] = ""
            return rows
        except Exception as e:
            errs.append(f"Overture: {type(e).__name__}: {e}")
            return list()

    pool = ThreadPoolExecutor(max_workers=24)
    futs = [
        pool.submit(_overture_job),
        pool.submit(fetch_osm_overpass_places, industry, state_code, city_filter, errs),
        pool.submit(fetch_npi_registry_supplement, industry, state_code, cities, errs),
    ]
    for q, label in q_pairs:
        futs.append(pool.submit(_web_discovery_worker, q, label, deep_places, errs))

    try:
        for f in as_completed(futs, timeout=DISCOVERY_TIME_BUDGET):
            try:
                raw.extend(f.result())
            except Exception as e:
                errs.append(f"Source warning: {type(e).__name__}")
    except FutTimeout:
        errs.append("Some slow sources timed out and were skipped.")
    pool.shutdown(wait=False, cancel_futures=True)

    dedup = {}
    for it in raw:
        site = it.get("Website", "")
        d = root_domain(site) if site and is_valid_company_site(site) else ""
        nk = re.sub(r"[^a-z0-9]", "", str(it.get("Business Name", "")).lower())
        if not d and not nk:
            continue
        key = d if d else f"local_{nk}_{str(it.get('Location', ''))[:35]}"
        if key in dedup:
            existing = dedup[key]
            if not existing.get("Phone") and it.get("Phone"):
                existing["Phone"] = it["Phone"]
            if not existing.get("Website") and d:
                existing["Website"] = site
            for sc_col in ("LinkedIn", "Facebook", "Instagram", "Other Socials", "Email"):
                if not existing.get(sc_col) and it.get(sc_col):
                    existing[sc_col] = it[sc_col]
            continue
        dedup[key] = it

    dedup = merge_npi_officials_into_businesses(dedup)
    ordered = sorted(dedup.values(), key=lambda x: (0 if x.get("Website") else 1, x.get("Business Name", "")))
    return ordered, state_code, len(q_pairs), list(dict.fromkeys(errs))

def safe_enrich_business(biz, deep_social_search=True):
    try:
        return enrich_single_business(if deep_social_search and not (social_cands["li"] and social_cands["fb"] and social_cands["ig"]):
    resolve_company_socials_via_search(name, location, dom, social_cands)
)
    except Exception:
        for k in ("Email", "LinkedIn", "Facebook", "Instagram", "Other Socials"):
            biz.setdefault(k, "")
        biz.setdefault("Website Status", "Unreachable" if biz.get("Website") else "No Website")
        biz["Verified"] = "Contact Only"
        biz["Last Verified"] = datetime.utcnow().strftime("%Y-%m-%d")
        biz["Confidence Score"] = score_business(biz)
        return biz


def enrich_batch(candidates, progress_cb=None, workers=48, deep_social_search=True):
    out, total = list(), len(candidates)
    if not total:
        return out
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(safe_enrich_business, c, deep_social_search) for c in candidates]
        for idx, fut in enumerate(as_completed(futs), 1):
            out.append(fut.result())
            if progress_cb:
                progress_cb(idx, total)
    return out

# ==============================================================================
# 10. SQLITE MASTER VAULT PERSISTENCE & AGGREGATOR POLLUTION AUTO-REPAIR
# ==============================================================================

BIZ_DB_COLS = (
    "domain", "business_name", "website", "email", "phone", "alt_phone", "phone_sources",
    "linkedin", "facebook", "instagram", "other_socials", "verified", "location",
    "state_code", "industry_tag", "updated_at", "first_seen", "last_verified",
    "site_status", "site_latency_ms", "accuracy", "email_check",
)
SCAN_MERGE_FIELDS = ("email", "phone", "linkedin", "facebook", "instagram", "other_socials")
WHOLESALE_FIELDS = ("alt_phone", "phone_sources", "email_check", "accuracy", "site_latency_ms")


def _build_biz_upsert_sql():
    sets = list((
        "business_name = COALESCE(NULLIF(excluded.business_name, ''), businesses.business_name)",
        "website = COALESCE(NULLIF(excluded.website, ''), businesses.website)",
        "verified = CASE WHEN excluded.verified IN ('', 'Not Scanned') THEN COALESCE(businesses.verified, excluded.verified) ELSE excluded.verified END",
        "state_code = COALESCE(NULLIF(excluded.state_code, ''), businesses.state_code)",
        "industry_tag = CASE WHEN instr(businesses.industry_tag, excluded.industry_tag) > 0 THEN businesses.industry_tag ELSE trim(businesses.industry_tag || ',' || excluded.industry_tag, ',') END",
        "first_seen = COALESCE(businesses.first_seen, excluded.first_seen)",
        "last_verified = COALESCE(NULLIF(excluded.last_verified, ''), businesses.last_verified)",
        "site_status = COALESCE(NULLIF(excluded.site_status, ''), businesses.site_status)",
        "updated_at = excluded.updated_at",
    ))
    for f in SCAN_MERGE_FIELDS:
        sets.append(
            f"{f} = CASE WHEN excluded.last_verified != '' "
            f"THEN COALESCE(NULLIF(excluded.{f}, ''), businesses.{f}) "
            f"ELSE COALESCE(NULLIF(businesses.{f}, ''), excluded.{f}) END"
        )
    for f in WHOLESALE_FIELDS:
        sets.append(
            f"{f} = CASE WHEN excluded.last_verified != '' THEN excluded.{f} "
            f"ELSE COALESCE(businesses.{f}, excluded.{f}) END"
        )
    marks = ", ".join("?" * len(BIZ_DB_COLS))
    return (
        f"INSERT INTO businesses ({', '.join(BIZ_DB_COLS)}) VALUES ({marks}) "
        f"ON CONFLICT(domain) DO UPDATE SET {', '.join(sets)}"
    )


BIZ_UPSERT_SQL = _build_biz_upsert_sql()

PEOPLE_UPSERT_SQL = (
    "INSERT INTO people ("
    "pkey, biz_key, business_name, website, person_name, title, email, email_status, "
    "linkedin, facebook, instagram, threads, phone, phone_source, source, source_url, "
    "confidence, state_code, location, updated_at"
    ") VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?) "
    "ON CONFLICT(pkey) DO UPDATE SET "
    "title = COALESCE(NULLIF(excluded.title, ''), people.title), "
    "email = COALESCE(NULLIF(excluded.email, ''), people.email), "
    "email_status = COALESCE(NULLIF(excluded.email_status, ''), people.email_status), "
    "linkedin = COALESCE(NULLIF(excluded.linkedin, ''), people.linkedin), "
    "facebook = COALESCE(NULLIF(excluded.facebook, ''), people.facebook), "
    "instagram = COALESCE(NULLIF(excluded.instagram, ''), people.instagram), "
    "threads = COALESCE(NULLIF(excluded.threads, ''), people.threads), "
    "phone = CASE WHEN COALESCE(people.phone, '') = '' THEN excluded.phone ELSE people.phone END, "
    "phone_source = CASE WHEN COALESCE(people.phone, '') = '' THEN excluded.phone_source ELSE people.phone_source END, "
    "source_url = COALESCE(NULLIF(excluded.source_url, ''), people.source_url), "
    "confidence = MIN(100, MAX(people.confidence, excluded.confidence) "
    "+ CASE WHEN instr(people.source, excluded.source) > 0 THEN 0 ELSE 10 END), "
    "source = CASE WHEN instr(people.source, excluded.source) > 0 THEN people.source "
    "ELSE people.source || ' + ' || excluded.source END, "
    "updated_at = excluded.updated_at"
)


def _ensure_columns(conn, table, cols):
    have = {r[1] for r in conn.execute(f"PRAGMA table_info({table})")}
    for name, typ in cols:
        if name not in have:
            conn.execute(f"ALTER TABLE {table} ADD COLUMN {name} {typ}")


def get_db_conn():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(
        "CREATE TABLE IF NOT EXISTS businesses ("
        "domain TEXT PRIMARY KEY, business_name TEXT, website TEXT, email TEXT, phone TEXT, "
        "linkedin TEXT, facebook TEXT, instagram TEXT, other_socials TEXT, verified TEXT, "
        "location TEXT, state_code TEXT, industry_tag TEXT, updated_at TEXT)"
    )
    conn.execute(
        "CREATE TABLE IF NOT EXISTS people ("
        "pkey TEXT PRIMARY KEY, biz_key TEXT, business_name TEXT, website TEXT, "
        "person_name TEXT, title TEXT, email TEXT, email_status TEXT, linkedin TEXT, "
        "phone TEXT, source TEXT, source_url TEXT, confidence INTEGER, state_code TEXT, "
        "location TEXT, updated_at TEXT)"
    )
    _ensure_columns(conn, "businesses", (
        ("alt_phone", "TEXT"), ("phone_sources", "TEXT"), ("first_seen", "TEXT"),
        ("last_verified", "TEXT"), ("site_status", "TEXT"), ("site_latency_ms", "INTEGER"),
        ("accuracy", "INTEGER"), ("email_check", "TEXT"),
    ))
    _ensure_columns(conn, "people", (
        ("facebook", "TEXT"), ("instagram", "TEXT"), ("threads", "TEXT"),
        ("phone_source", "TEXT"), ("li_checked", "INTEGER DEFAULT 0"),
    ))
    conn.execute("CREATE INDEX IF NOT EXISTS idx_biz_state ON businesses(state_code)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_biz_status ON businesses(site_status)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_people_state ON people(state_code)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_people_biz ON people(biz_key)")
    conn.commit()
    return conn


def repair_aggregator_pollution():
    conn = get_db_conn()
    rows = conn.execute("SELECT domain, business_name, location FROM businesses").fetchall()
    bad_domains = [d for d, _, _ in rows if d and is_aggregator_host(d)]
    if not bad_domains:
        conn.close()
        return 0
    repaired = 0
    for old_dom in bad_domains:
        conn.execute("DELETE FROM people WHERE biz_key = ?", (old_dom,))
        row = conn.execute("SELECT business_name, location FROM businesses WHERE domain = ?", (old_dom,)).fetchone()
        if row:
            b_name, b_loc = row
            nk = re.sub(r"[^a-z0-9]", "", str(b_name or "").lower())
            new_key = f"local_{nk}_{str(b_loc or '')[:35]}"
            conn.execute(
                "UPDATE OR IGNORE businesses SET domain = ?, website = '', site_status = 'No Website', "
                "linkedin = '', facebook = '', instagram = '', other_socials = '', "
                "email = '', email_check = '', last_verified = '', verified = 'Phone Only' WHERE domain = ?",
                (new_key, old_dom),
            )
            conn.execute("DELETE FROM businesses WHERE domain = ?", (old_dom,))
            repaired += 1
    conn.commit()
    conn.close()
    return repaired


def compute_biz_key(r):
    site = str(r.get("Website", "") or "").strip()
    if site and is_valid_company_site(site):
        dom = root_domain(site)
        if dom:
            return dom
    nk = re.sub(r"[^a-z0-9]", "", str(r.get("Business Name", "")).lower())
    return f"local_{nk}_{str(r.get('Location', ''))[:35]}"


def save_businesses_to_vault(records, state_code="", industry_tag=""):
    if not records:
        return 0
    now = datetime.utcnow().isoformat()
    today = now[:10]
    tag = industry_tag.lower().strip()
    rows = list()
    for r in records:
        score = r.get("Confidence Score")
        lat = r.get("Site Latency (ms)")
        raw_site = str(r.get("Website", "") or "").strip()
        clean_ws = raw_site if (raw_site and is_valid_company_site(raw_site)) else ""
        rows.append((
            compute_biz_key(r),
            r.get("Business Name", ""),
            clean_ws,
            r.get("Email", ""),
            r.get("Phone", ""),
            r.get("Alt Phone", ""),
            r.get("Phone Sources", ""),
            r.get("LinkedIn", ""),
            r.get("Facebook", ""),
            r.get("Instagram", ""),
            r.get("Other Socials", ""),
            r.get("Verified", ""),
            r.get("Location", ""),
            r.get("_state") or state_code,
            tag,
            now,
            today,
            r.get("Last Verified", ""),
            r.get("Website Status", ""),
            int(lat) if str(lat).isdigit() else None,
            int(score) if str(score).isdigit() else None,
            r.get("Email Check", ""),
        ))
    conn = get_db_conn()
    conn.executemany(BIZ_UPSERT_SQL, rows)
    conn.commit()
    conn.close()
    return len(rows)


def save_people_to_vault(records, state_code=""):
    now = datetime.utcnow().isoformat()
    rows = list()
    for r in records:
        people = r.get("_people") or list()
        if not people:
            continue
        key = compute_biz_key(r)
        st_code = r.get("_state") or state_code
        raw_site = str(r.get("Website", "") or "").strip()
        clean_ws = raw_site if (raw_site and is_valid_company_site(raw_site)) else ""
        for p in people:
            name = str(p.get("name", "")).strip()
            nk = re.sub(r"[^a-z]", "", name.lower())
            if not nk:
                continue
            email = str(p.get("email", "")).lower().strip()
            phone = p.get("phone", "")
            rows.append((
                f"{key}|{nk}",
                key,
                r.get("Business Name", ""),
                clean_ws,
                name,
                p.get("title", ""),
                email,
                "Found on site" if email else "",
                p.get("linkedin", ""),
                p.get("facebook", ""),
                p.get("instagram", ""),
                p.get("threads", ""),
                phone,
                (p.get("phone_source") or p.get("source", "")) if phone else "",
                p.get("source", ""),
                p.get("source_url", ""),
                int(p.get("confidence", 55)),
                st_code,
                r.get("Location", ""),
                now,
            ))
    if not rows:
        return 0
    conn = get_db_conn()
    conn.executemany(PEOPLE_UPSERT_SQL, rows)
    conn.commit()
    conn.close()
    return len(rows)

def vault_lookup_map(keys):
    cols = (
        "business_name", "website", "email", "phone", "alt_phone", "phone_sources",
        "linkedin", "facebook", "instagram", "other_socials", "verified", "location",
        "site_status", "site_latency_ms", "last_verified", "accuracy", "email_check",
    )
    names = (
        "Business Name", "Website", "Email", "Phone", "Alt Phone", "Phone Sources",
        "LinkedIn", "Facebook", "Instagram", "Other Socials", "Verified", "Location",
        "Website Status", "Site Latency (ms)", "Last Verified", "Confidence Score", "Email Check",
    )
    out = {}
    keys = list(dict.fromkeys(keys))
    conn = get_db_conn()
    for i in range(0, len(keys), 500):
        chunk = keys[i:i + 500]
        marks = ",".join("?" * len(chunk))
        cur = conn.execute(f"SELECT domain, {', '.join(cols)} FROM businesses WHERE domain IN ({marks})", chunk)
        for row in cur:
            dom_val = row[0] and b_key = row[0]
            out[dom_val] = dict(zip(names, [x if x is not None else "" for x in row[1:]]))
    conn.close()
    return out


def fetch_key_contacts_map(keys):
    out = {}
    keys = list(dict.fromkeys(keys))
    conn = get_db_conn()
    for i in range(0, len(keys), 500):
        chunk = keys[i:i + 500]
        marks = ",".join("?" * len(chunk))
        cur = conn.execute(
            f"SELECT biz_key, person_name, title, email, linkedin, facebook, instagram, threads, phone, phone_source "
            f"FROM people WHERE biz_key IN ({marks}) ORDER BY confidence DESC",
            chunk,
        )
        for row in cur:
            b_key = row
            out.setdefault(b_key, tuple(x or "" for x in row[1:]))
    conn.close()
    return out


def query_vault_records(industry_tag="", state_code="", location_text="", city=""):
    conn = get_db_conn()
    clauses, params = list(), list()
    if industry_tag:
        clauses.append("LOWER(industry_tag) LIKE ?")
        params.append(f"%{industry_tag.lower().strip()}%")
    if state_code:
        clauses.append("UPPER(state_code) = ?")
        params.append(state_code.upper())
    if city:
        clauses.append("LOWER(location) LIKE ?")
        params.append(f"%{city.lower().strip()}%")
    elif location_text and not state_code:
        clauses.append("LOWER(location) LIKE ?")
        params.append(f"%{location_text.lower().strip()}%")
    where_sql = f"WHERE {' AND '.join(clauses)}" if clauses else ""
    cur = conn.execute(
        f"SELECT business_name, website, email, phone, alt_phone, phone_sources, linkedin, "
        f"facebook, instagram, other_socials, verified, location, site_status, "
        f"site_latency_ms, last_verified, accuracy, email_check "
        f"FROM businesses {where_sql} ORDER BY COALESCE(accuracy, 0) DESC LIMIT 50000",
        params,
    )
    rows = cur.fetchall()
    conn.close()
    cols = (
        "Business Name", "Website", "Email", "Phone", "Alt Phone", "Phone Sources", "LinkedIn",
        "Facebook", "Instagram", "Other Socials", "Verified", "Location", "Website Status",
        "Site Latency (ms)", "Last Verified", "Confidence Score", "Email Check",
    )
    return [dict(zip(cols, [x if x is not None else "" for x in row])) for row in rows]


def fetch_stale_businesses(limit=500):
    conn = get_db_conn()
    rows = conn.execute(
        "SELECT business_name, website, email, phone, phone_sources, linkedin, facebook, "
        "instagram, other_socials, location, state_code FROM businesses "
        "WHERE website IS NOT NULL AND website != '' "
        "ORDER BY COALESCE(last_verified, '') ASC, updated_at ASC LIMIT ?",
        (limit,),
    ).fetchall()
    conn.close()
    keys = (
        "Business Name", "Website", "Email", "Phone", "Phone Sources",
        "LinkedIn", "Facebook", "Instagram", "Other Socials", "Location", "_state",
    )
    return [dict(zip(keys, [x or "" for x in row])) for row in rows]


def get_vault_metrics():
    conn = get_db_conn()
    (total,) = conn.execute("SELECT COUNT(*) FROM businesses").fetchone()
    (social,) = conn.execute(
        "SELECT COUNT(*) FROM businesses WHERE linkedin != '' OR facebook != '' OR instagram != '' OR other_socials != ''"
    ).fetchone()
    (email,) = conn.execute("SELECT COUNT(*) FROM businesses WHERE email != ''").fetchone()
    (live_sites,) = conn.execute("SELECT COUNT(*) FROM businesses WHERE site_status LIKE 'Live%'").fetchone()
    (p_total,) = conn.execute("SELECT COUNT(*) FROM people").fetchone()
    (p_soc,) = conn.execute(
        "SELECT COUNT(*) FROM people WHERE linkedin != '' OR facebook != '' OR instagram != '' OR threads != ''"
    ).fetchone()
    conn.close()
    return total, social, email, live_sites, p_total, p_soc

# ==============================================================================
# 11. CLI BACKGROUND HARVESTER (OPTIONAL HEADLESS EXECUTION)
# ==============================================================================

def run_cli_harvest(batches=1, refresh_minutes=15):
    all_states = list(STATE_HUBS.keys())
    all_industries = list(INDUSTRY_TAXONOMY.keys())
    for i in range(batches):
        state = random.choice(all_states).title()
        industry = random.choice(all_industries).title()
        print(f"[Batch {i + 1}/{batches}] Harvesting {industry} in {state}...")
        cands, state_code, _, errs = run_full_discovery(industry, state, deep_places=True)
        for e in errs:
            print(f"  warning: {e}")
        with_sites = [c for c in cands if c.get("Website")][:500]
        no_sites = [c for c in cands if not c.get("Website")]
        for ns in no_sites:
            prep_unscanned(ns)
        enriched = enrich_batch(with_sites, workers=40, deep_social_search=True) if with_sites else list()
        records = enriched + no_sites
        saved = save_businesses_to_vault(records, state_code=state_code, industry_tag=industry)
        people = save_people_to_vault(records, state_code=state_code)
        print(f"  Saved {saved:,} businesses and {people:,} decision-makers.")

    if refresh_minutes > 0:
        deadline = time.time() + refresh_minutes * 60
        refreshed = 0
        while time.time() < deadline:
            stale = fetch_stale_businesses(400)
            if not stale:
                break
            done_batch = enrich_batch(stale, workers=40, deep_social_search=True)
            save_businesses_to_vault(done_batch)
            save_people_to_vault(done_batch)
            refreshed += len(done_batch)
            print(f"  Re-verified {refreshed:,} stale records...")


# ==============================================================================
# 12. STREAMLIT PORTAL UI (MASTER VAULT + LIVE DISCOVERY + REAL-TIME AUDITOR)
# ==============================================================================

DISPLAY_COLS = (
    "Business Name", "Website", "Website Status", "Site Latency (ms)",
    "Phone", "Alt Phone", "Phone Sources", "Email", "Email Check",
    "LinkedIn", "Facebook", "Instagram", "Other Socials",
    "Verified", "Confidence Score", "Last Verified",
    "Key Contact", "Key Contact Email", "Official Phone", "Official Phone Source",
    "Key Contact LinkedIn", "Key Contact Facebook", "Key Contact Instagram", "Key Contact Threads",
    "Location",
)
CONTACT_DETAIL_KEYS = (
    "Key Contact Email", "Key Contact LinkedIn", "Key Contact Facebook",
    "Key Contact Instagram", "Key Contact Threads", "Official Phone", "Official Phone Source",
)
COLUMN_RENAME_MAP = {"Phone": "Company Phone", "Alt Phone": "Alt Company Phone"}


def build_display_dataframe(records):
    df = pd.DataFrame(records).reindex(columns=list(DISPLAY_COLS))
    score = pd.to_numeric(df["Confidence Score"], errors="coerce")
    lat = pd.to_numeric(df["Site Latency (ms)"], errors="coerce")
    df = df.fillna("")
    df["Confidence Score"] = score
    df["Site Latency (ms)"] = lat
    return df.rename(columns=COLUMN_RENAME_MAP)


def get_pending_scans(records, cutoff_date):
    return [
        r for r in records
        if not r.get("_tried") and str(r.get("Last Verified", "")) < cutoff_date
    ]


def attach_key_contacts(records):
    contacts = fetch_key_contacts_map([compute_biz_key(r) for r in records])
    for r in records:
        c = contacts.get(compute_biz_key(r))
        if c:
            p_name, p_title, p_em, p_li, p_fb, p_ig, p_th, p_ph, p_psrc = c
            r["Key Contact"] = f"{p_name} — {p_title}"
            r["Key Contact Email"] = p_em
            r["Key Contact LinkedIn"] = p_li
            r["Key Contact Facebook"] = p_fb
            r["Key Contact Instagram"] = p_ig
            r["Key Contact Threads"] = p_th
            r["Official Phone"] = p_ph
            r["Official Phone Source"] = p_psrc
        else:
            r["Key Contact"] = ""
            for k in CONTACT_DETAIL_KEYS:
                r[k] = ""


def render_streamlit_portal():
    import streamlit as st

    st.set_page_config(page_title="US Business, Website Health & Social Portal", layout="wide")

    if "db_repaired" not in st.session_state:
        repaired_cnt = repair_aggregator_pollution()
        st.session_state["db_repaired"] = repaired_cnt
        if repaired_cnt:
            st.toast(f"Auto-repaired {repaired_cnt} legacy aggregator records in Master Vault.")

    @st.cache_data(ttl=21600, max_entries=6, show_spinner=False)
    def cached_multi_discovery(industry, location, deep):
        return run_full_discovery(industry, location, deep_places=deep)

    @st.cache_data(ttl=180)
    def cached_vault_filters():
        conn = get_db_conn()
        states = [r[0] for r in conn.execute("SELECT DISTINCT state_code FROM businesses WHERE state_code != '' ORDER BY 1")]
        verified = [r[0] for r in conn.execute("SELECT DISTINCT verified FROM businesses WHERE verified != '' ORDER BY 1")]
        site_stats = [r[0] for r in conn.execute("SELECT DISTINCT site_status FROM businesses WHERE site_status != '' ORDER BY 1")]
        raw_tags = [r[0] for r in conn.execute("SELECT DISTINCT industry_tag FROM businesses WHERE industry_tag != ''")]
        p_states = [r[0] for r in conn.execute("SELECT DISTINCT state_code FROM people WHERE state_code != '' ORDER BY 1")]
        conn.close()
        tags = sorted({t.strip() for row in raw_tags for t in row.split(",") if t.strip()})
        return states, verified, site_stats, tags, p_states

    def execute_batch_enrichment(records, batch_size, max_minutes, state_code, industry, cutoff, deep_social):
        todo_all = get_pending_scans(records, cutoff)
        total = len(todo_all)
        if not total:
            return 0
        deadline = time.time() + max_minutes * 60 if max_minutes > 0 else time.time() + 3600
        bar = st.progress(0, text=f"Auditing websites live & extracting company + personal socials ({total:,} queued)...")
        done = 0
        while True:
            chunk = get_pending_scans(records, cutoff)[:batch_size]
            if not chunk:
                break
            for r in chunk:
                r["_tried"] = True
            base = done
            enrich_batch(
                chunk,
                progress_cb=lambda d, t, b=base: bar.progress(
                    min((b + d) / total, 1.0),
                    text=f"Audited {b + d:,} of {total:,} businesses (Live Website Status + Company & Personal Socials)...",
                ),
                workers=48,
                deep_social_search=deep_social,
            )
            save_businesses_to_vault(chunk, state_code=state_code, industry_tag=industry)
            save_people_to_vault(chunk, state_code=state_code)
            done += len(chunk)
            if max_minutes == 0 or time.time() >= deadline:
                break
        bar.empty()
        cached_vault_filters.clear()
        return done
    v_total, v_social, v_email, v_live, p_total, p_soc = get_vault_metrics()
    st.title("🔎 US Business, Live Website Health & Social Intelligence Portal")
    st.caption(
        "All 50 U.S. States & 650+ Cities • Overture + OpenStreetMap + Web + NPI • "
        "Real-Time Website Status Auditor • Company & Personal Social Profiles"
    )

    m1, m2, m3, m4, m5, m6 = st.columns(6)
    m1.metric("Saved Businesses", f"{v_total:,}")
    m2.metric("Live Good Websites", f"{v_live:,}")
    m3.metric("With Company Socials", f"{v_social:,}")
    m4.metric("With Verified Emails", f"{v_email:,}")
    m5.metric("Owners / Decision-Makers", f"{p_total:,}")
    m6.metric("People With Socials", f"{p_soc:,}")

    st.divider()

    with st.expander("📂 Browse Master Vault (All Saved Businesses & Personal Profiles)"):
        states, verified_list, site_statuses, tags, p_states = cached_vault_filters()
        tab_biz, tab_ppl, tab_clean = st.tabs((
            "Businesses & Website Health",
            "Owners / Decision-Makers & Personal Socials",
            "Vault Maintenance",
        ))

        with tab_biz:
            f1, f2, f3, f4 = st.columns(4)
            v_state = f1.selectbox("State", list(("All",)) + states, key="vb_state")
            v_ind = f2.selectbox("Industry", list(("All",)) + tags, key="vb_ind")
            v_ver = f3.selectbox("Verification", list(("All",)) + verified_list, key="vb_ver")
            v_site = f4.selectbox("Website Status", list(("All",)) + site_statuses, key="vb_site")

            g1, g2, g3, g4 = st.columns((3, 1, 1, 1))
            v_text = g1.text_input("Search business name, website or city", key="vb_text")
            v_need_email = g2.checkbox("Has Email", key="vb_email")
            v_need_soc = g3.checkbox("Has Socials", key="vb_soc")
            v_limit = g4.selectbox("Max Rows", (1000, 5000, 20000, 50000), key="vb_limit")

            clauses, params = list(), list()
            if v_state != "All":
                clauses.append("state_code = ?")
                params.append(v_state)
            if v_ind != "All":
                clauses.append("LOWER(industry_tag) LIKE ?")
                params.append(f"%{v_ind.lower()}%")
            if v_ver != "All":
                clauses.append("verified = ?")
                params.append(v_ver)
            if v_site != "All":
                clauses.append("site_status = ?")
                params.append(v_site)
            if v_text.strip():
                lk = f"%{v_text.strip().lower()}%"
                clauses.append("(LOWER(business_name) LIKE ? OR LOWER(website) LIKE ? OR LOWER(location) LIKE ?)")
                params.extend((lk, lk, lk))
            if v_need_email:
                clauses.append("email != ''")
            if v_need_soc:
                clauses.append("(linkedin != '' OR facebook != '' OR instagram != '' OR other_socials != '')")

            where_sql = f"WHERE {' AND '.join(clauses)}" if clauses else ""
            conn = get_db_conn()
            tot_match = conn.execute(f"SELECT COUNT(*) FROM businesses {where_sql}", params).fetchone()[0]
            df_vault = pd.read_sql_query(
                f"SELECT business_name AS 'Business Name', website AS 'Website', "
                f"site_status AS 'Website Status', site_latency_ms AS 'Latency (ms)', "
                f"phone AS 'Company Phone', alt_phone AS 'Alt Phone', "
                f"phone_sources AS 'Phone Sources', email AS 'Email', "
                f"email_check AS 'Email Check', linkedin AS 'LinkedIn', "
                f"facebook AS 'Facebook', instagram AS 'Instagram', "
                f"other_socials AS 'Other Socials', verified AS 'Verified', "
                f"accuracy AS 'Confidence Score', last_verified AS 'Last Verified', "
                f"location AS 'Location', state_code AS 'State', industry_tag AS 'Industry' "
                f"FROM businesses {where_sql} "
                f"ORDER BY COALESCE(accuracy, 0) DESC, COALESCE(last_verified, '') DESC "
                f"LIMIT {int(v_limit)}",
                conn,
                params=params,
            )
            conn.close()
            st.write(f"**{tot_match:,}** matching businesses in Master Vault (showing {len(df_vault):,})")
            st.dataframe(df_vault, use_container_width=True, hide_index=True)
            st.download_button(
                f"⬇️ Download {len(df_vault):,} Vault Businesses (CSV)",
                df_vault.to_csv(index=False).encode("utf-8"),
                "master_vault_businesses.csv",
                "text/csv",
                key="vb_dl",
            )

        with tab_ppl:
            p1, p2, p3, p4, p5 = st.columns((1.2, 2.8, 1, 1, 1))
            vp_state = p1.selectbox("State", list(("All",)) + p_states, key="vp_state")
            vp_text = p2.text_input("Search person, title or business", key="vp_text")
            vp_email = p3.checkbox("Has Email", key="vp_email")
            vp_li = p4.checkbox("Has LinkedIn", key="vp_li")
            vp_soc = p5.checkbox("Has IG/FB/Threads", key="vp_soc")

            q1, q2, _ = st.columns((1.5, 1.5, 2))
            batch_n = q1.selectbox("Batch size for personal social lookup", (20, 50, 100, 250), index=1, key="vp_bn")
            if q2.button("🔍 Find Personal Socials (LI + IG + FB + Threads)", key="vp_find"):
                conn = get_db_conn()
                st_filter = "AND state_code = ?" if vp_state != "All" else ""
                st_params = (vp_state, int(batch_n)) if vp_state != "All" else (int(batch_n),)
                missing_rows = conn.execute(
                    f"SELECT pkey, person_name, business_name, location, linkedin, instagram, facebook, threads "
                    f"FROM people WHERE (linkedin = '' OR instagram = '' OR facebook = '') {st_filter} "
                    f"ORDER BY confidence DESC LIMIT ?",
                    st_params,
                ).fetchall()
                conn.close()
                if not missing_rows:
                    st.info("No officials waiting for personal social enrichment.")
                else:
                    pbar = st.progress(0, text="Searching personal LinkedIn, Instagram, Facebook & Threads...")
                    now_iso = datetime.utcnow().isoformat()
                    hits = 0

                    def _enrich_one_person(row_tuple):
                        pkey, pname, bname, loc, li, ig, fb, th = row_tuple
                        res_s = resolve_person_socials_via_search(pname, bname, loc)
                        return (
                            pkey,
                            li or res_s.get("linkedin", ""),
                            ig or res_s.get("instagram", ""),
                            fb or res_s.get("facebook", ""),
                            th or res_s.get("threads", ""),
                        )

                    updates = list()
                    with ThreadPoolExecutor(max_workers=12) as pool:
                        futs = [pool.submit(_enrich_one_person, r) for r in missing_rows]
                        for idx, f in enumerate(as_completed(futs), 1):
                            pk, n_li, n_ig, n_fb, n_th = f.result()
                            if n_li or n_ig or n_fb or n_th:
                                hits += 1
                            updates.append((n_li, n_ig, n_fb, n_th, now_iso, pk))
                            pbar.progress(idx / len(missing_rows), text=f"Checked {idx}/{len(missing_rows)} people...")
                    pbar.empty()
                    conn = get_db_conn()
                    conn.executemany(
                        "UPDATE people SET linkedin = ?, instagram = ?, facebook = ?, threads = ?, "
                        "li_checked = 1, updated_at = ? WHERE pkey = ?",
                        updates,
                    )
                    conn.commit()
                    conn.close()
                    st.success(f"Enriched {len(updates)} decision-makers ({hits} matched with personal social profiles).")

            p_clauses, p_params = list(), list()
            if vp_state != "All":
                p_clauses.append("state_code = ?")
                p_params.append(vp_state)
            if vp_text.strip():
                lk = f"%{vp_text.strip().lower()}%"
                p_clauses.append("(LOWER(person_name) LIKE ? OR LOWER(title) LIKE ? OR LOWER(business_name) LIKE ?)")
                p_params.extend((lk, lk, lk))
            if vp_email:
                p_clauses.append("email != ''")
            if vp_li:
                p_clauses.append("linkedin != ''")
            if vp_soc:
                p_clauses.append("(instagram != '' OR facebook != '' OR threads != '')")

            p_where = f"WHERE {' AND '.join(p_clauses)}" if p_clauses else ""
            conn = get_db_conn()
            p_tot = conn.execute(f"SELECT COUNT(*) FROM people {p_where}", p_params).fetchone()[0]
            df_ppl = pd.read_sql_query(
                f"SELECT person_name AS 'Person', title AS 'Title', business_name AS 'Business', "
                f"website AS 'Website', email AS 'Personal/Work Email', phone AS 'Direct Phone', "
                f"linkedin AS 'Personal LinkedIn', instagram AS 'Personal Instagram', "
                f"facebook AS 'Personal Facebook', threads AS 'Personal Threads', "
                f"confidence AS 'Confidence', source AS 'Source', "
                f"state_code AS 'State', location AS 'Location' "
                f"FROM people {p_where} ORDER BY confidence DESC, updated_at DESC LIMIT 10000",
                conn,
                params=p_params,
            )
            conn.close()
            st.write(f"**{p_tot:,}** owners / decision-makers in Master Vault (showing {len(df_ppl):,})")
            st.dataframe(df_ppl, use_container_width=True, hide_index=True)
            st.download_button(
                f"⬇️ Download {len(df_ppl):,} People & Personal Socials (CSV)",
                df_ppl.to_csv(index=False).encode("utf-8"),
                "master_vault_people_socials.csv",
                "text/csv",
                key="vp_dl",
            )

        with tab_clean:
            if st.button("🧹 Run Aggregator Domain Cleanup Now"):
                cnt = repair_aggregator_pollution()
                cached_vault_filters.clear()
                st.success(f"Cleaned {cnt} aggregator/directory rows.")

    preset_cats = list(("Custom Keyword...",)) + [c.title() for c in INDUSTRY_TAXONOMY.keys()]
    state_presets = list(("Custom City or State...",)) + [s.title() for s in STATE_HUBS.keys()]

    p1, p2 = st.columns(2)
    with p1:
        selected_cat = st.selectbox("Quick Select U.S. Industry Category", preset_cats)
    with p2:
        selected_state = st.selectbox("Quick Select U.S. State (or enter a city below)", state_presets)

    c1, c2, c3, c4 = st.columns((2.2, 2.0, 1.3, 1.3))
    with c1:
        default_ind = "" if selected_cat == "Custom Keyword..." else selected_cat
        industry = st.text_input("Industry or Specific Keyword", value=default_ind, placeholder="e.g. Home Care, Plumbing, Dental, HVAC")
    with c2:
        default_loc = "" if selected_state == "Custom City or State..." else selected_state
        location = st.text_input("US State or City", value=default_loc, placeholder="e.g. Texas, FL, Austin, TX")
    with c3:
        scan_limit = st.selectbox("Businesses audited per batch", (250, 500, 1000, 2500), index=1)
    with c4:
        st.write("")
        st.write("")
        run_btn = st.button("Search & Audit Live", type="primary", use_container_width=True)

    s1, s2 = st.columns(2)
    with s1:
        auto_min = s1.selectbox("Auto-audit websites & socials continuously for (minutes)", (0, 5, 10, 20, 30), index=1)
    with s2:
        fresh_days = s2.selectbox("Re-verify live website status older than (days)", (7, 30, 90), index=1)

    o1, o2, o3, o4, o5, o6 = st.columns((1.1, 1.2, 1.1, 1.1, 1.0, 1.3))
    with o1:
        deep_grid = st.checkbox("Deep Multi-City Grid", value=True)
    with o2:
        deep_socials = st.checkbox("Deep Personal Social Search", value=True)
    with o3:
        only_verified = st.checkbox("Has Email or Socials", value=False)
    with o4:
        include_vault = st.checkbox("Merge Master Vault", value=True)
    with o5:
        live_only = st.checkbox("Live Websites Only", value=False)
    with o6:
        min_score = st.slider("Min Confidence Score", 0, 100, 0)

    if run_btn:
        if not industry or not location:
            st.warning("Please select or enter both an industry and a U.S. state or city.")
        else:
            cutoff = (datetime.utcnow() - timedelta(days=fresh_days)).strftime("%Y-%m-%d")
            with st.spinner("Discovering thousands of businesses from Overture Maps, OpenStreetMap, Web & NPI..."):
                cands, state_code, q_count, errs = cached_multi_discovery(industry, location, deep_grid)

            vmap = vault_lookup_map([compute_biz_key(c) for c in cands])
            for c in cands:
                prep_unscanned(c)
                v = vmap.get(compute_biz_key(c))
                if not v:
                    continue
                stored = {
                    k: val for k, val in v.items()
                    if val not in ("", None) and k not in ("Business Name", "Location", "Website")
                }
                if str(stored.get("Last Verified", "")) < cutoff:
                    for k in ("Phone", "Alt Phone", "Phone Sources", "Confidence Score", "Last Verified", "Website Status"):
                        stored.pop(k, None)
                c.update(stored)

            final_records = cands
            save_businesses_to_vault(final_records, state_code=state_code, industry_tag=industry)
            save_people_to_vault(final_records, state_code=state_code)

            if include_vault:
                loc_key = location.strip().lower()
                is_st = loc_key in STATE_HUBS or len(loc_key) == 2
                city_q = "" if is_st else location.split(",")[0].strip()
                vault_rows = query_vault_records(
                    industry_tag=industry,
                    state_code=state_code,
                    location_text=location,
                    city=city_q,
                )
                seen_keys = {compute_biz_key(r) for r in final_records}
                for vr in vault_rows:
                    bk = compute_biz_key(vr)
                    if bk not in seen_keys:
                        seen_keys.add(bk)
                        final_records.append(vr)

            execute_batch_enrichment(final_records, scan_limit, auto_min, state_code, industry, cutoff, deep_socials)
            attach_key_contacts(final_records)

            st.session_state["active_results"] = {
                "records": final_records,
                "industry": industry,
                "location": location,
                "errs": errs,
                "state_code": state_code,
                "cutoff": cutoff,
            }
    res = st.session_state.get("active_results")
    if res:
        left_queue = get_pending_scans(res["records"], res["cutoff"])
        if left_queue:
            st.info(
                f"**{len(left_queue):,}** businesses are queued for live website health & social profile auditing."
            )
            if st.button(f"🔄 Audit & Enrich Next {min(scan_limit, len(left_queue)):,} Businesses Now", type="primary"):
                execute_batch_enrichment(
                    res["records"], scan_limit, auto_min, res["state_code"], res["industry"], res["cutoff"], deep_socials
                )
                attach_key_contacts(res["records"])
                st.rerun()

        df = build_display_dataframe(res["records"])
        if only_verified:
            df = df[df["Verified"].isin(("Full Verified", "Email Found", "Socials Found"))]
        if live_only:
            df = df[df["Website Status"].astype(str).str.startswith("Live")]
        if min_score > 0:
            df = df[df["Confidence Score"].fillna(0) >= min_score]

        df["_rank_boost"] = (
            (df["Key Contact"] != "").astype(int) * 3
            + (df["Email"] != "").astype(int) * 2
            + df["Website Status"].astype(str).str.startswith("Live").astype(int)
        )
        df = df.sort_values(list(("Confidence Score", "_rank_boost")), ascending=False, na_position="last", kind="stable").drop(
            columns="_rank_boost"
        )

        if df.empty:
            st.error("No businesses matched your current filters. Try relaxing filters or broadening your location.")
        else:
            n_live = int(df["Website Status"].astype(str).str.startswith("Live").sum())
            n_broken = int(df["Website Status"].astype(str).str.startswith(("Broken", "Unreachable", "Parked")).sum())
            n_social = int(
                ((df["LinkedIn"] != "") | (df["Facebook"] != "") | (df["Instagram"] != "") | (df["Other Socials"] != "")).sum()
            )
            n_email = int((df["Email"] != "").sum())
            n_people = int((df["Key Contact"] != "").sum())
            n_p_soc = int(
                ((df["Key Contact LinkedIn"] != "") | (df["Key Contact Instagram"] != "") | (df["Key Contact Facebook"] != "")).sum()
            )

            st.success(
                f"**{len(df):,}** businesses for **{res['industry']}** in **{res['location']}** | "
                f"Live Sites: **{n_live:,}** • Broken/Down/Parked: **{n_broken:,}** • "
                f"Company Socials: **{n_social:,}** • Emails: **{n_email:,}** • "
                f"Decision-Makers: **{n_people:,}** ({n_p_soc:,} with personal socials)"
            )
            st.dataframe(df, use_container_width=True, hide_index=True)

            export_df = df.copy()
            export_df["Company Phone (Dial E164)"] = export_df["Company Phone"].map(to_dial)
            export_df["Official Phone (Dial E164)"] = export_df["Official Phone"].map(to_dial)
            safe_slug = "".join(ch if ch.isalnum() else "_" for ch in f"{res['industry']}_{res['location']}").lower()
            st.download_button(
                f"⬇️ Download All {len(export_df):,} Enriched Leads (CSV)",
                export_df.to_csv(index=False).encode("utf-8"),
                f"{safe_slug}_full_intelligence.csv",
                "text/csv",
            )

        if res.get("errs"):
            with st.expander("Source & Network Diagnostics"):
                for e in res["errs"]:
                    st.write(e)


if __name__ == "__main__":
    if "--harvest" in sys.argv:
        parser = argparse.ArgumentParser(description="Headless US Business & Social Harvester")
        parser.add_argument("--harvest", action="store_true", help="Run background harvest batches")
        parser.add_argument("--batches", type=int, default=1, help="Number of state/industry batches")
        parser.add_argument("--refresh-minutes", type=int, default=15, help="Minutes to re-verify stale sites")
        args, _ = parser.parse_known_args()
        run_cli_harvest(batches=args.batches, refresh_minutes=args.refresh_minutes)
    else:
        try:
            render_streamlit_portal()
        except Exception as fatal_err:
            import streamlit as st
            st.error(f"Portal Runtime Error ({type(fatal_err).__name__}): {fatal_err}")
            st.code(traceback.format_exc(), language="python")

