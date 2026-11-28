"""Fetch and cache LMFDB Belyi data (public API, JSON).

Collections: belyi_passports (one row per passport) and belyi_galmaps (one row per
Galois orbit, with all permutation triples of the orbit and its base field).
Cached under data/lmfdb/ so every downstream result is reproducible offline.
"""
import json
import os
import time
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "..", "data", "lmfdb")
API = "https://www.lmfdb.org/api/{table}/?"


def _get(table, params):
    """Fetch one API page with curl (the API serves a captcha page to some
    non-curl user agents).  Requests are paced at ~1/s and cached by the caller."""
    import subprocess
    url = API.format(table=table) + urllib.parse.urlencode(params)
    for attempt in range(5):
        time.sleep(1.0)
        out = subprocess.run(["curl", "-s", "-m", "60", url], capture_output=True, text=True)
        try:
            return json.loads(out.stdout)
        except Exception:
            time.sleep(5 + 5 * attempt)
    raise RuntimeError("failed: " + url)


def fetch_all(table, query, fields, name):
    os.makedirs(CACHE, exist_ok=True)
    path = os.path.join(CACHE, name + ".json")
    if os.path.exists(path):
        return json.load(open(path))
    rows, offset = [], 0
    while True:
        params = dict(query)
        params.update(_format="json", _fields=",".join(fields), _offset=offset, _limit=100)
        page = _get(table, params)
        data = page.get("data", [])
        rows.extend(data)
        if len(data) < 100:
            break
        offset += 100
    json.dump(rows, open(path, "w"), indent=0)
    return rows


PASSPORT_FIELDS = ["plabel", "deg", "g", "group", "lambdas", "num_orbits", "pass_size",
                   "geomtype", "is_primitive", "aut_group", "maxdegbf"]
GALMAP_FIELDS = ["label", "plabel", "deg", "g", "group", "lambdas", "orbit_size", "pass_size",
                 "base_field", "base_field_label", "triples", "embeddings", "map", "curve",
                 "aut_group", "is_primitive"]


def split_passports():
    """All LMFDB passports with at least two Galois orbits."""
    return [r for r in all_passports() if r["num_orbits"] >= 2]


def all_passports():
    return fetch_all("belyi_passports", {}, PASSPORT_FIELDS, "all_passports")


def galmaps_for(plabel):
    safe = plabel.replace("/", "_")
    return fetch_all("belyi_galmaps", {"plabel": plabel}, GALMAP_FIELDS, "galmaps_" + safe)


def triple_from_lmfdb(t):
    """LMFDB stores [s0, s1, s_inf] as 1-based image lists.  Returns 0-based tuples."""
    return tuple(tuple(v - 1 for v in p) for p in t)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["split"]:
        rows = split_passports()
        print(len(rows), "split passports")
    else:
        for row in galmaps_for(sys.argv[1]):
            print(json.dumps({k: row[k] for k in ("label", "orbit_size", "base_field", "triples")}))
