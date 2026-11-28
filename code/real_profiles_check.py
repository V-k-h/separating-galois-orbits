"""Test of the conventions of real_profiles.py against numerical path lifting (sage -python real_profiles_check.py).

For every real embedding of every distinct stored map of the genus-0 and genus-1 census passports:
the dessin realised by the embedding (numeric path lifting, repo code) must admit the exact real-circle
profile computed by real_profiles.map_profiles / elliptic_profiles from the map.  Path lifting is only used to
test the conventions here; orbit_partition_exact.py does not use it.  Writes data/orbit_partition_exact/real_profiles_check.json.
"""
import json
import os
import signal
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import numpy as np  # noqa: E402
from sage.all import QQ, AA  # noqa: E402

import orbit_partition_exact as o  # noqa: E402
import real_profiles as rp  # noqa: E402
from belyidb_maps import raw_maps, sage_map, numeric, embeddings  # noqa: E402
from monodromy import monodromy  # noqa: E402
import genus1_monodromy as g1  # noqa: E402  (monodromy_pencil)
from census_belyi_check import curve_maps  # noqa: E402


def real_cf(K):
    if K is QQ:
        return [(None, e) for e in embeddings(K)]
    out = []
    for e in embeddings(K):
        z = e(K.gen())
        if abs(z.imag()) < 1e-40:
            out.append((float(z.real()), e))
    return out


def aa_index(K, x):
    if K is QQ:
        return 0
    ems = K.embeddings(AA)
    d = [abs(float(f(K.gen())) - x) for f in ems]
    k = int(np.argmin(d))
    scale = max(1.0, abs(x))
    assert d[k] < 1e-12 * scale, (d[k], x)
    assert len(d) == 1 or sorted(d)[1] > 1e-8 * scale, sorted(d)[:2]
    return k


class TO(Exception):
    pass


def alarm(*a):
    raise TO()


def main():
    signal.signal(signal.SIGALRM, alarm)
    census = json.loads((REPO / 'data/census.json').read_text())
    names = sys.argv[1:]
    stats = dict(ok=0, bad=0, failed=0, maps=0)
    bad = []
    for row in census:
        name, g = row['name'], row['genus']
        if g == 2 or (names and name not in names):
            continue
        if g == 0:
            recs = [r for r in raw_maps(name) if r['genus0']]
            seen = set()
            for rec in recs:
                key = o.normalized_key(rec, 0)
                if key in seen:
                    continue
                seen.add(key)
                K, f = sage_map(rec)
                rc = real_cf(K)
                if not rc:
                    continue
                stats['maps'] += 1
                profs = rp.map_profiles(rec)
                for x, e in rc:
                    signal.alarm(120)
                    try:
                        num, den = numeric(f, e)
                        (s0, s1), _ = monodromy(num, den)
                    except Exception as ex:  # noqa: BLE001
                        stats['failed'] += 1
                        print(name, rec['index'], 'tracking failed', type(ex).__name__, flush=True)
                        continue
                    finally:
                        signal.alarm(0)
                    p = profs[aa_index(K, x)]
                    allowed = rp.triple_profiles((tuple(s0), tuple(s1)))
                    ok = p in allowed
                    stats['ok' if ok else 'bad'] += 1
                    if not ok:
                        bad.append((name, rec['index'], x, p, sorted(allowed)))
                        print('MISMATCH', name, rec['index'], p, sorted(allowed), flush=True)
        else:
            seen = set()
            for crec in curve_maps(name, 1):
                k = crec[0]
                key = o.normalized_key(crec, 1)
                if key in seen:
                    continue
                seen.add(key)
                data = o.normal_form(*o.curve_data(*crec))
                K = data[0]
                PX, h, f, A, B, Q = o.univariate(data)
                R0, R1, R2 = B * B - h * A * B - f * A * A, -2 * B * Q + h * A * Q, Q * Q
                G = R0.gcd(R1).gcd(R2)
                P = [R0 // G, R1 // G, R2 // G]
                rc = real_cf(K)
                if not rc:
                    continue
                stats['maps'] += 1
                try:
                    profs = rp.elliptic_profiles(crec)
                except Exception as ex:  # noqa: BLE001
                    print(name, k, 'elliptic_profiles failed', type(ex).__name__, ex, flush=True)
                    stats['failed'] += len(rc)
                    continue
                Kc = K
                for x, e in rc:
                    signal.alarm(120)
                    try:
                        Pn = [np.array([complex(e(c)) for c in reversed(pp.list())]) if pp != 0 else np.zeros(1, dtype=complex) for pp in P]
                        s0, s1 = g1.monodromy_pencil(Pn)
                    except Exception as ex:  # noqa: BLE001
                        stats['failed'] += 1
                        print(name, k, 'tracking failed', type(ex).__name__, flush=True)
                        continue
                    finally:
                        signal.alarm(0)
                    if Kc is not QQ and K is not QQ:
                        assert Kc.defining_polynomial() == K.defining_polynomial(), (name, k)
                    p = profs[aa_index(Kc, x)]
                    allowed = rp.triple_profiles((tuple(s0), tuple(s1)), True)
                    ok = p in allowed
                    stats['ok' if ok else 'bad'] += 1
                    if not ok:
                        bad.append((name, k, x, p, sorted(allowed)))
                        print('MISMATCH', name, k, p, sorted(allowed), flush=True)
        print(name, 'done', stats, flush=True)
    print('TOTAL', stats, flush=True)
    json.dump(dict(stats=stats, bad=[list(map(str, b)) for b in bad]), open(REPO / 'data' / 'orbit_partition_exact' / 'real_profiles_check.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
