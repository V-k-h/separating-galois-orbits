"""Numerical monodromy and wreath recursions of Belyi-extending maps.

Base point b = 1/2.  Generators of pi_1(P^1 - {0,1,oo}, b):
    g0 = circle |t| = 1/2, counterclockwise, starting at b;
    g1 = circle |t-1| = 1/2, counterclockwise, starting at b;
    g_oo = (g0 g1)^(-1).
Homotopy classes of loops at b are read off from crossings with the two cuts
    C0 = {-i y : y > 0}   (downward ray from 0),
    C1 = {1 - i y : y > 0} (downward ray from 1);
their complement in C - {0,1} is simply connected and contains b, and g0 (resp. g1)
crosses C0 (resp. C1) exactly once, from left to right.  So a loop's class is the
word recording its crossings: C0 left->right = g0, right->left = g0^-1, same for C1.

For a Belyi-extending map phi in Q(z) (a Belyi map with phi({0,1,oo}) in {0,1,oo})
of degree m, choose paths pi_j from b to the points y_j of phi^-1(b):
    pi_j = segment [b, b + 0.3i] followed by segment [b + 0.3i, y_j].
The lift of g_i through phi starting at y_j ends at some y_j'; the class
w_{i,j} = [pi_j * lift * pi_j'^-1] in pi_1(U, b) together with j -> j' is the
wreath recursion of phi.  For a dessin beta with monodromy rho (rho(g0)=s0,
rho(g1)=s1, right actions), the dessin phi o beta has monodromy on {0..m-1} x {0..d-1}:
    (j, x) -> (j', x^{rho(w_{i,j})}).
"""
import numpy as np

B = 0.5
LIFT = 0.3j


def gen_path(i):
    if i == 0:
        return lambda s: 0.5 * np.exp(2j * np.pi * s)
    if i == 1:
        return lambda s: 1 + 0.5 * np.exp(1j * (np.pi + 2 * np.pi * s))
    raise ValueError


def fibre(num, den, t):
    """Roots of num - t*den (numpy poly coefficient arrays, highest degree first)."""
    n = len(num) - 1
    dd = len(den) - 1
    deg = max(n, dd)
    a = np.zeros(deg + 1, dtype=complex)
    a[deg - n:] += num
    a[deg - dd:] -= t * np.asarray(den, dtype=complex)
    # strip leading zeros (should not happen on our loops for Belyi-extending maps)
    k = 0
    while abs(a[k]) < 1e-300:
        k += 1
    return np.roots(a[k:])


def track(num, den, path, start=None, h0=1 / 512, hmin=1e-9):
    """Continue the fibre along t = path(s), s in [0,1].  Returns array of shape
    (deg, nsteps) of root trajectories, rows in the order of `start` (or of the
    fibre at s=0)."""
    cur = fibre(num, den, path(0.0)) if start is None else np.array(start, dtype=complex)
    traj = [cur.copy()]
    s, h = 0.0, h0
    n = len(cur)
    while s < 1.0:
        h = min(h, 1.0 - s)
        new = fibre(num, den, path(s + h))
        if len(new) != n:
            raise RuntimeError("degree drop on path")
        D = np.abs(cur[:, None] - new[None, :])
        idx = D.argmin(axis=1)
        sep = np.min(np.abs(new[:, None] - new[None, :]) + np.eye(n) * 1e300)
        moved = D[np.arange(n), idx].max()
        if len(set(idx.tolist())) == n and moved < 0.2 * sep:
            cur = new[idx]
            traj.append(cur.copy())
            s += h
            if moved < 0.05 * sep:
                h *= 1.6
        else:
            h /= 2
            if h < hmin:
                raise RuntimeError("step size underflow")
    return np.array(traj).T


def match(points, targets):
    D = np.abs(np.asarray(points)[:, None] - np.asarray(targets)[None, :])
    idx = D.argmin(axis=1)
    assert len(set(idx.tolist())) == len(targets), "ambiguous match"
    return idx


def monodromy(num, den):
    """Monodromy (s0, s1) of the rational map num/den, as right actions on the
    fibre over b (ordered as returned by `fibre`)."""
    base = fibre(num, den, B)
    out = []
    for i in (0, 1):
        tr = track(num, den, gen_path(i), start=base)
        out.append(tuple(int(k) for k in match(tr[:, -1], base)))
    return tuple(out), base


# ---------------------------------------------------------------- words

def _crossings(poly):
    """Signed crossing word of a polyline (closed loop at b) with the cuts."""
    word = []
    z = np.asarray(poly)
    for k in range(len(z) - 1):
        z1, z2 = z[k], z[k + 1]
        hits = []
        for a, letter in ((0.0, 1), (1.0, 2)):
            r1, r2 = z1.real - a, z2.real - a
            if (r1 < 0) != (r2 < 0):
                u = (-r1) / (r2 - r1)
                y = z1.imag + u * (z2.imag - z1.imag)
                if y < 0:
                    hits.append((u, letter if r1 < 0 else -letter))
        # a long segment can cross both cuts: record them in the order met along the segment
        word.extend(l for _, l in sorted(hits))
    return reduce_word(word)


def reduce_word(w):
    out = []
    for a in w:
        if out and out[-1] == -a:
            out.pop()
        else:
            out.append(a)
    return out


def _approach(y, n=64):
    p1 = B + np.linspace(0, 1, n) * LIFT
    p2 = (B + LIFT) + np.linspace(0, 1, n) * (y - (B + LIFT))
    return np.concatenate([p1, p2[1:]])


def wreath_recursion(num, den):
    """For a Belyi-extending map phi = num/den, return
    (fibre, [(perm_i, [word_{i,j}]) for i in (0,1)])."""
    ys = fibre(num, den, B)
    rec = []
    for i in (0, 1):
        tr = track(num, den, gen_path(i), start=ys)
        perm = match(tr[:, -1], ys)
        words = []
        for j in range(len(ys)):
            loop = np.concatenate([_approach(ys[j]), tr[j, 1:], _approach(ys[perm[j]])[::-1][1:]])
            words.append(_crossings(loop))
        rec.append((tuple(int(p) for p in perm), words))
    return ys, rec


def eval_word(word, s0, s1):
    """rho(word) as a permutation (right action, letters applied left to right)."""
    from perm import inv, mul, identity
    gens = {1: s0, -1: inv(s0), 2: s1, -2: inv(s1)}
    r = identity(len(s0))
    for a in word:
        r = mul(r, gens[a])
    return r


def compose(rec, s0, s1):
    """Monodromy (S0, S1) of phi o beta from the wreath recursion of phi and the
    monodromy (s0, s1) of beta."""
    d = len(s0)
    out = []
    for perm, words in rec:
        m = len(perm)
        img = [0] * (m * d)
        for j in range(m):
            w = eval_word(words[j], s0, s1)
            for x in range(d):
                img[j * d + x] = perm[j] * d + w[x]
        out.append(tuple(img))
    return tuple(out)
