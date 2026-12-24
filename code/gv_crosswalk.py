"""Crosswalk between the stored orbits of the census and the certified monodromy of Guillemot--Voight (Data check,
Section 5 and Appendix A, "Database: orbit partition").

    python3 gv_crosswalk.py [GV_CHECKOUT]        (default: ../data/cache/belyi-monodromy, see `make gvdata`)

Guillemot and Voight (arXiv:2604.15562, repository https://gitlab.inria.fr/aguillem/belyi-monodromy, commit
213afa1771896875c3d5d387d10801b23c12a8a4) computed, by certified path tracking, the monodromy triple of every LMFDB
Belyi map under every complex embedding of its field; the triples are in results/<label>.json, key "triples".
This script uses only those triples, not their pass/fail flags.  For every passport of the census and every stored
orbit O (BelyiDB triples) it looks for a Guillemot--Voight entry and ONE relabelling tau of {0, 1, oo}, by a
Moebius transformation and applied to all embeddings of the map, such that tau maps the set of tracked triples onto
the set of dessins of O.  As the embeddings of one Belyi map realise one Galois orbit and a fixed Moebius
relabelling commutes with the Galois action, O is then a Galois orbit.

Both sources store triples with s_oo s1 s0 = 1 in right action (checked for every triple).  The six relabellings
are those of Guillemot--Voight (belyi.sage, rho): t -> 1-t gives (s1, s0, s1^-1 s0^-1) and t -> 1/t gives
(s1^-1 s0^-1, s1, s0) in their product convention (Sage: g*h = first g, then h), and the others are composites.
Dessins are compared by the canonical form of (s0, s1) under simultaneous conjugation.

Output: data/gv_crosswalk.json (one record per stored orbit, with the entry, tau, the entry's own flags and the
SHA-256 of its result file) and a summary on stdout.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from perm import canonical, identity, inv, mul          # noqa: E402

DATA = os.path.join(HERE, "..", "data")
GV_COMMIT = "213afa1771896875c3d5d387d10801b23c12a8a4"


def A(s):
    """t -> 1 - t."""
    a, b, _ = s
    return (b, a, mul(inv(b), inv(a)))


def B(s):
    """t -> 1/t."""
    a, b, _ = s
    return (mul(inv(b), inv(a)), b, a)


ACTIONS = [("t", lambda s: s), ("1-t", A), ("1/t", B), ("1/(1-t)", lambda s: A(B(s))),
           ("(t-1)/t", lambda s: B(A(s))), ("t/(t-1)", lambda s: A(B(A(s))))]


def product_ok(s):
    a, b, c = s
    return mul(mul(c, b), a) == identity(len(a))


def parse_cycles(text, d):
    img = list(range(d))
    for cyc in re.findall(r"\(([^()]*)\)", text):
        pts = [int(x) - 1 for x in cyc.split(",") if x.strip()]
        for i, x in enumerate(pts):
            img[x] = pts[(i + 1) % len(pts)]
    return tuple(img)


def dessin(s):
    return canonical((s[0], s[1]))[0]


def main():
    gv = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(DATA, "cache", "belyi-monodromy"))
    try:
        head = subprocess.run(["git", "-C", gv, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    except OSError:
        head = ""
    print("Guillemot--Voight checkout:", head or "(not a git checkout)",
          "(pinned commit)" if head == GV_COMMIT else "WARNING: not the pinned commit %s" % GV_COMMIT)
    census = json.load(open(os.path.join(DATA, "census.json")))
    db = {r["name"]: r for r in json.load(open(os.path.join(DATA, "belyidb_orbits.json")))}

    entries = defaultdict(list)            # (group, sorted partitions) -> labels
    files = {}
    for fn in sorted(os.listdir(os.path.join(gv, "results"))):
        if not fn.endswith(".json"):
            continue
        label = fn[:-5]
        group, parts, _ = label.split("-")
        entries[(group, tuple(sorted(parts.split("_"))))].append(label)
        files[label] = os.path.join(gv, "results", fn)
    print(len(files), "entries")

    records, by_passport = [], {}
    for r in census:
        name = r["name"]
        group, _, l0, l1, loo, _ = name.split("-")
        d = int(r["degree"])
        key = (group, tuple(sorted(".".join(l) for l in (l0, l1, loo))))
        cands = entries.get(key, [])
        tracked = {}
        for lab in cands:
            raw = open(files[lab], "rb").read()
            info = json.loads(raw)
            ts = [tuple(parse_cycles(x, d) for x in t) for t in info.get("triples") or []]
            assert all(product_ok(t) for t in ts), lab
            tracked[lab] = dict(triples=ts, sha256=hashlib.sha256(raw).hexdigest(),
                                flags={k: info.get(k) for k in ("triples check", "lax triples check",
                                                                "monodromy group check")},
                                status=info.get("status", ""))
        used, ok = set(), True
        for oi, orb in enumerate(db[name]["orbits"]):
            st = [tuple(tuple(v - 1 for v in p) for p in t) for t in orb]
            assert all(product_ok(t) for t in st), name
            target = {dessin(t) for t in st}
            assert len(target) == len(st), name
            match = None
            for lab, e in tracked.items():
                if lab in used or not e["triples"]:
                    continue
                for tau, act in ACTIONS:
                    moved = [act(t) for t in e["triples"]]
                    assert all(product_ok(t) for t in moved), (lab, tau)
                    if {dessin(t) for t in moved} == target:
                        match = (lab, tau)
                        break
                if match:
                    break
            rec = dict(passport=name, orbit=oi, size=len(st))
            if match:
                lab, tau = match
                used.add(lab)
                e = tracked[lab]
                rec.update(entry=lab, relabelling=tau, embeddings=len(e["triples"]), entry_flags=e["flags"],
                           sha256=e["sha256"])
            else:
                ok = False
                rec.update(entry=None, candidates=sorted(cands))
            records.append(rec)
        by_passport[name] = ok

    json.dump(dict(gv_commit=GV_COMMIT, gv_head=head, orbits=records), open(os.path.join(DATA, "gv_crosswalk.json"),
                                                                               "w"), indent=1)
    good = [n for n, v in by_passport.items() if v]
    print(len(good), "of", len(by_passport), "passports: every stored orbit is the relabelled set of tracked triples"
          " of one entry, by one Moebius relabelling per entry")
    nontriv = sorted({(x["passport"], x["entry"], x["relabelling"]) for x in records
                      if x.get("entry") and x["relabelling"] != "t"})
    print(len(nontriv), "orbits need a relabelling other than the identity")
    for p, lab, tau in nontriv:
        print("   ", p, lab, tau)
    lax_only = [x for x in records if x.get("entry") and not x["entry_flags"]["lax triples check"]]
    print(len(lax_only), "matched orbits whose entry fails Guillemot--Voight's own lax check")
    for x in lax_only:
        print("   ", x["passport"], x["entry"])
    print("passports not covered:")
    for n, v in by_passport.items():
        if not v:
            miss = [x for x in records if x["passport"] == n and not x.get("entry")]
            print("   ", n, "unmatched orbits", [x["orbit"] for x in miss], "candidate entries",
                  miss[0].get("candidates"))


if __name__ == "__main__":
    main()
