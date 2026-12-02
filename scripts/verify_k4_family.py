"""
Exact rational & 120-digit numerical verification of the compact explicit k = 4
quadratic family at u = 5 (all 6 rational nodes <= 32 bits, weights <= 177 bits,
W = 362 bits, c = 10), which is also completely formalized and kernel-verified
in Lean 4.36.0 (lean/SumOfSquareRoots/K4UpperBound.lean).

This proves r(n, 4) = O(n^{-15/2}) directly in exact rational arithmetic,
improving Qian & Wang (Inform. Process. Lett., 2006), r(n, 4) = O(n^{-13/2}),
by a full factor of n.
"""

import math
import sympy as sp
import mpmath as mp


def disc_2atom(m):
    det = sp.expand(m[1] ** 2 - m[0] * m[2])
    s_num = sp.expand(-m[2] * m[1] + m[3] * m[0])
    p_num = sp.expand(-m[1] * m[3] + m[2] ** 2)
    return s_num, p_num, det, sp.expand(s_num**2 - 4 * p_num * det)


def shift_moments(m, r):
    return [sp.expand(m[i + 1] - r * m[i]) for i in range(len(m) - 1)]


def fermat_step(poly_expr, var):
    p = sp.Poly(poly_expr, var)
    c4, c3, c2, c1, c0 = [sp.Rational(p.nth(i)) for i in [4, 3, 2, 1, 0]]
    assert c4 > 0
    sn, ok1 = sp.integer_nthroot(c4.p, 2)
    sd, ok2 = sp.integer_nthroot(c4.q, 2)
    assert ok1 and ok2
    av = sp.Rational(sn, sd)
    bv = c3 / (2 * av)
    gv = (c2 - bv**2) / (2 * av)
    denom = 2 * bv * gv - c1
    assert denom != 0
    x0 = (c0 - gv**2) / denom
    y0 = abs(av * x0**2 + bv * x0 + gv)
    assert p.eval(x0) == y0**2
    return x0, y0


def main():
    u_val = sp.Integer(5)
    mu = []
    for m in range(10):
        bm = sp.binomial(sp.Rational(1, 2), m)
        s = sum(
            sp.binomial(sp.Rational(1, 2), m + j)
            * sp.binomial(m + j, 2 * j)
            * (u_val**j)
            for j in range(m + 1)
        )
        mu.append(sp.simplify(2 * s / bm))

    # Compact prefix (t1, t2, t3) = (-11/4, -7/4, 1/8) + 1 Fermat quartic step on E_2
    prefix = [sp.Rational(-11, 4), sp.Rational(-7, 4), sp.Rational(1, 8)]
    t_var = sp.Symbol("t")
    m_cur = list(mu)
    for r in prefix:
        m_cur = shift_moments(m_cur, r)

    m_sh = shift_moments(m_cur, t_var)
    _, _, _, D_poly = disc_2atom(m_sh[:4])
    t4, _ = fermat_step(D_poly, t_var)
    m_cur = [val.subs(t_var, t4) for val in m_sh]

    s_n, p_n, det_v, d_n = disc_2atom(m_cur[:4])
    assert det_v != 0 and d_n > 0
    sn, ok1 = sp.integer_nthroot(d_n.p, 2)
    sd, ok2 = sp.integer_nthroot(d_n.q, 2)
    assert ok1 and ok2
    rdisc = sp.Rational(sn, sd) / abs(det_v)
    s_v = s_n / det_v
    t5 = (-s_v - rdisc) / 2
    t6 = (-s_v + rdisc) / 2
    ts = prefix + [t4, t5, t6]

    expected_ts = [
        sp.Rational(-11, 4),
        sp.Rational(-7, 4),
        sp.Rational(1, 8),
        sp.Rational(-1950401, 4041576),
        sp.Rational(-2304476651, 923949684),
        sp.Rational(-182532769, 1258501356),
    ]
    assert ts == expected_ts, f"Node mismatch: {ts}"
    assert len(set(ts)) == 6

    V = sp.Matrix(6, 6, lambda i, j: ts[j] ** i)
    w = list(V.LUsolve(sp.Matrix(mu[:6])))
    pos = sum(1 for v in w if v > 0)
    neg = sum(1 for v in w if v < 0)
    assert pos == 4 and neg == 2, f"Unexpected signature (+{pos}, -{neg})"

    for m in range(8):
        diff_m = sum(w[j] * (ts[j] ** m) for j in range(6)) - mu[m]
        assert diff_m == 0, f"Moment {m} mismatch!"
    err8 = sum(w[j] * (ts[j] ** 8) for j in range(6)) - mu[8]
    assert err8 != 0

    # Verify exact normalized w^8 cancellation coefficient matching Lean's K4UpperBound.lean
    # w = c^2/m^2 = 100/m^2, x^2 = w/5, so pure term is sqrt(1 + (t_i/5)*w)
    c_val = 10
    coeff_w8 = sp.binomial(sp.Rational(1, 2), 8) * err8 / (u_val**8)
    expected_coeff_w8 = -sp.Rational(
        161866452303987151320657971, 8982960457411404238124954419200000
    )
    assert coeff_w8 == expected_coeff_w8, f"w^8 coeff mismatch: {coeff_w8}"

    # Verify integer clearing W and integer offsets q_i = 20 * t_i * A_i^2 (c = 10, u = 5 => c^2/u = 20)
    W = math.lcm(*(int(wi.q) for wi in w))
    assert W == 9094250254557411281239535807589500589789003829219025224031628690202790866619774564972370229494719796191022240
    As = [int(abs(wi) * W) for wi in w]
    qs = []
    for Ai, ti in zip(As, ts):
        q_exact = sp.Rational(20) * ti * (Ai**2)
        assert q_exact.q == 1, f"Non-integer offset {q_exact}!"
        qs.append(int(q_exact))

    # Numerical check at m = 10^6 using 120-digit precision
    mp.mp.dps = 120
    m_test = mp.mpf(10**6)
    pos_sum = mp.mpf(0)
    neg_sum = mp.mpf(0)
    for wi, Ai, qi in zip(w, As, qs):
        term = mp.sqrt(mp.mpf(Ai) ** 2 * m_test**2 + mp.mpf(qi))
        if wi > 0:
            pos_sum += term
        else:
            neg_sum += term
    # Conjugate pair: B = W, c = 10, u = 5 -> W^2*(m^2 +/- 10*m + 20)
    neg_sum += mp.sqrt(mp.mpf(W) ** 2 * (m_test**2 + 10 * m_test + 20))
    neg_sum += mp.sqrt(mp.mpf(W) ** 2 * (m_test**2 - 10 * m_test + 20))
    delta_num = pos_sum - neg_sum
    pred_lead = mp.mpf(W) * mp.mpf(int(coeff_w8.p)) / mp.mpf(int(coeff_w8.q)) * (mp.mpf(100) ** 8)
    ratio = (delta_num * (m_test**15)) / pred_lead
    assert abs(ratio - 1) < mp.mpf("1e-9"), f"Asymptotic mismatch: ratio = {ratio}"

    print(f"Compact k = 4 family at u = {u_val} (formalized in Lean 4: K4UpperBound.lean)")
    print(f"W = {W.bit_length()} bits ({len(str(W))} digits), c = {c_val}")
    print("6 distinct rational nodes (all <= 32 bits):")
    for idx, (ti, wi) in enumerate(zip(ts, w), 1):
        print(
            f"  i={idx}: t_i = {ti} (bits {ti.p.bit_length()}/{ti.q.bit_length()}), "
            f"w_i ≈ {float(wi):+.6f} ({'+' if wi > 0 else '-'}, bits {wi.p.bit_length()}/{wi.q.bit_length()})"
        )
    print(f"Signature: (+{pos}, -{neg})")
    print("Exact moments 0..7 all zero: True")
    print(f"Exact w^8 coeff = {coeff_w8} (approx {float(coeff_w8):.6e})")
    print(f"Numerical check at m=10^6: (Delta_4(m)*m^15) / leading_coeff = {mp.nstr(ratio, 15)}")
    print("[OK] Compact explicit k = 4 family verified in exact rational arithmetic: r(n, 4) = O(n^{-15/2})!")


if __name__ == "__main__":
    main()
