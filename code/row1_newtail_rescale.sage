# Row 1 at p = 7: the new tail of the bad Q-rational dessin (map 3).
# Final identity: the reduced equation is -(z^8 - T z + 1). Run: sage row1_newtail_rescale.sage
# detect_caseD_tail.sage
import sys
from pathlib import Path

sys.path.insert(0, ".")
from belyidb_maps import raw_maps, sage_map


def v7_rat(q):
    q = QQ(q)
    return Infinity if q == 0 else q.valuation(7)


def lower_newton_slopes(coeffs, p=7):
    """Return {(slope = -dy/dx): multiplicity} for sum coeffs[k]*u^k."""
    pts = [(k, QQ(c).valuation(p)) for k, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (y2 - y1) * (x3 - x2) >= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    slopes = {}
    for i in range(len(hull) - 1):
        dx = hull[i + 1][0] - hull[i][0]
        dy = hull[i + 1][1] - hull[i][1]
        s = QQ(-dy) / QQ(dx)
        slopes[s] = slopes.get(s, 0) + dx
    return slopes


def integral_num_den(f_rat):
    """Given f_rat in Frac(QQ[x]), return coprime integral N(x), D(x) in ZZ[x]."""
    num = f_rat.numerator()
    den = f_rat.denominator()
    L = lcm([QQ(c).denominator() for c in list(num) + list(den)])
    Rx = PolynomialRing(ZZ, "x")
    return Rx(num * L), Rx(den * L)


def analyze_map(index):
    recs = raw_maps("8T50-[10,10,3]-521-521-3311-g0")
    rec = [r for r in recs if r["index"] == index][0]
    K, f = sage_map(rec)
    assert K == QQ
    N, D = integral_num_den(f)
    print(f"=== Map index {index} ===")
    print("N mod 7 factor:", N.change_ring(GF(7)).factor() if N.change_ring(GF(7)) != 0 else "0 (vanishes mod 7)")
    print("D mod 7 factor:", D.change_ring(GF(7)).factor())
    print("(N-D) mod 7 factor:", (N - D).change_ring(GF(7)).factor())

    # 1. Global discriminant check in t
    Rt.<t> = PolynomialRing(QQ)
    Rx_t.<x> = PolynomialRing(Rt)
    Ft_global = Rx_t(N) - t * Rx_t(D)
    disc_t = Ft_global.discriminant()
    print("disc_x(N - t*D) factored:", disc_t.factor())

    # 2. Check if all poles & 1-points collapse mod 7; locate 0:1 center
    D7 = D.change_ring(GF(7))
    roots_D7 = D7.roots()
    if len(roots_D7) != 1 or roots_D7[0][1] != 8:
        print("No single mod-7 collision of degree 8 (good reduction control).\n")
        return

    # Find the simple zero of N(x) (corresponding to 0:1)
    simple_zeros = [r for r, mult in N.change_ring(QQ).roots() if mult == 1]
    assert len(simple_zeros) == 1
    a0 = simple_zeros[0]
    print(f"Detected 0:1 collision center a0 = {a0} (mod 7 = {GF(7)(a0)})")

    # 3. Newton polygons & pairwise root-difference valuations at a0 + u
    Ru_t.<u> = PolynomialRing(Rt)
    Ru_w_base.<w> = PolynomialRing(QQ)
    Ru_w.<uu> = PolynomialRing(Ru_w_base)

    den_a0 = ZZ(a0.denominator()) ** 8
    F_tu = Ru_t((N(a0 + u) - t * D(a0 + u)) * den_a0)

    print("\nLocal analysis around u = x - a0 for t in {2,3,4,5,6}:")
    for tv in [2, 3, 4, 5, 6]:
        Ft_u = F_tu.map_coefficients(lambda c: c(tv)).change_ring(QQ)
        coeff_vals = [v7_rat(c) for c in Ft_u.list()]
        np_slopes = lower_newton_slopes(Ft_u.list(), 7)

        # Resultant Delta(w) = Res_u(F_t(u), F_t(u + w)) / w^8 (degree 56; each unordered pair counted twice)
        Ft_uw = Ru_w([QQ(c) for c in Ft_u.list()])
        res_w = Ft_uw.resultant(Ft_uw(uu + w))
        Delta_w = res_w // (w ** 8)
        pair_slopes_2x = lower_newton_slopes(Delta_w.list(), 7)
        pair_vals = {s: mult // 2 for s, mult in pair_slopes_2x.items()}
        print(f"  t={tv}: v7(coeffs)={coeff_vals}, NP slopes={np_slopes}, 28 pair-diff vals={pair_vals}")

    # 4. Exact rescaling x = a0 + pi^9 * y, t = 4 + pi^7 * tt with pi^8 = 7
    R_res.<pi, tt, y> = PolynomialRing(QQ)
    expr_scaled = (N(a0 + pi**9 * y) - (4 + pi**7 * tt) * D(a0 + pi**9 * y)) * den_a0
    poly_y = PolynomialRing(PolynomialRing(QQ, ["pi", "tt"]), "y")(expr_scaled)

    R_tt.<tt_> = PolynomialRing(GF(7))
    R_y.<y_> = PolynomialRing(R_tt)
    lead_terms = {}
    min_val_overall = Infinity
    for k, ck in enumerate(poly_y.list()):
        if ck == 0:
            continue
        # For each monomial pi^a * tt^b, valuation in pi is a + 8 * v7(coeff)
        mon_vals = []
        for (a, b), coeff in ck.dict().items():
            vc = 8 * v7_rat(coeff) + a
            mon_vals.append((vc, b, coeff))
        min_vk = min(m[0] for m in mon_vals)
        min_val_overall = min(min_val_overall, min_vk)
        lead_poly_k = sum(
            GF(7)(coeff / (7 ** v7_rat(coeff))) * (tt_ ** b)
            for vc, b, coeff in mon_vals if vc == min_vk
        )
        lead_terms[k] = (min_vk, lead_poly_k)

    print(f"\nRescaling x = {a0} + pi^9 y, t = 4 + pi^7 tt (pi^8 = 7):")
    print(f"  Minimum pi-valuation = {min_val_overall}")
    for k in sorted(lead_terms):
        vk, lp = lead_terms[k]
        print(f"  y^{k}: min v_pi = {vk}, leading mod pi = {lp}")

    rescaled_eq = sum(lead_terms[k][1] * (y_ ** k) for k in lead_terms if lead_terms[k][0] == min_val_overall)
    print(f"  Reduced curve (divided by pi^{min_val_overall}, mod pi): {rescaled_eq} = 0")

    # Verify isomorphism with z^7 + 1/z = T over GF(49)
    F49 = GF(49, "a")
    alphas = [z for z in F49 if z != 0 and z**8 == F49(2)]
    alpha = alphas[0]
    R_z.<T, z> = PolynomialRing(F49)
    # Check rescaled_eq(y = alpha * z, tt = T / (5 * alpha)) == 3 * (z^8 - T*z + 1)
    T_map = T / (F49(5) * alpha)
    lhs = F49(3)*(alpha*z)**8 - F49(2)*T_map*(alpha*z) - F49(1)
    rhs = -(z**8 - T*z + 1)
    print(f"  With alpha = {alpha} (alpha^8 = 2 in GF(49)), y = alpha*z, T = 5*alpha*tt:")
    print(f"  Reduced eq == -(z^8 - T*z + 1), i.e. T = z^7 + 1/z: {lhs == rhs}\n")


analyze_map(3)
analyze_map(11)
