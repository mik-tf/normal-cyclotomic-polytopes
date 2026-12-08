#!/usr/bin/env python3
"""100% zero-float, zero-scipy independent verification in Q(zeta_m) mod Phi_m(x)
of the Universal 8-Octant Even Splicing Theorem and Even Free-Sum / Tensor Lifting.

Proves non-normality directly in Z[zeta_m] for 10 representative even cyclotomic
polytopes covering:
  - Base 3x5x7 face:              C_210 (2*3*5*7)
  - 1-axis & 2-axis splicing:     C_330 (2*3*5*11), C_390 (2*3*5*13), C_462 (2*3*7*11)
  - All 3 axes + Octant 8 corner: C_770 (2*5*7*11), C_910 (2*5*7*13)
  - Even prime-power free-sum:    C_420 (4*3*5*7)
  - Odd prime-power free-sum:     C_630 (2*9*5*7)
  - Mixed prime-power free-sum:   C_1260 (4*9*5*7)
  - 4-odd-prime tensor lift:      C_2310 (2*3*5*7*11)
"""
from __future__ import annotations

import json
from math import gcd
from pathlib import Path
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

# --- Exact integer base tables (zero floating point) ---
A0 = [
    [[ 0,-1, 0, 0, 0, 1, 0],
     [-1, 0, 0, 0,-1, 0, 0],
     [-1, 0, 0, 0, 0, 0, 1],
     [ 0, 1, 1, 1, 0, 0, 0],
     [ 0, 0, 1, 1, 0, 0, 0]],
    [[ 0,-2,-1,-1, 0, 0, 0],
     [ 0, 0, 0, 0, 0, 0, 1],
     [ 0, 0, 0, 0, 1, 0, 2],
     [ 0, 0, 0, 0, 0,-1, 0],
     [ 0,-1, 0, 0, 0,-1, 0]],
    [[ 1, 0, 0, 0, 1, 2, 0],
     [ 0, 1, 0, 0, 0, 1, 0],
     [-1, 0,-1,-1, 0, 0, 0],
     [ 0, 1, 0, 0, 0, 0,-1],
     [ 0, 0, 0, 0, 0, 0,-1]],
]

# Y0 = Y0_7 / 7 (exact denominator 7, off-support entries in {-6..6})
Y0_7 = [
    [[-5,-7,-5, 6,-2, 7, 6],
     [ 7, 6,-3,-3,-7,-1, 1],
     [ 7, 6,-6,-3, 6,-3,-7],
     [-6,-7, 7, 7,-3, 1, 1],
     [-3, 2, 7,-7, 6,-4,-1]],
    [[-2, 7, 7,-7,-5, 0, 0],
     [-6, 1, 6, 6, 6,-6,-7],
     [ 0,-1,-1,-4,-7, 6, 7],
     [ 2, 0,-6,-1, 6,-7, 6],
     [ 6,-7,-6, 6, 0, 7,-6]],
    [[ 7, 0,-2, 1, 7,-7,-6],
     [-1,-7,-3,-3, 1, 7, 6],
     [-7,-5, 7, 7, 1,-3, 0],
     [ 4, 7,-1,-6,-3, 6,-7],
     [-3, 5,-1, 1,-6,-3, 7]],
]

# Axis-1 extender (5x7): EU = EU_3 / 3 (exact denominator 3, off-support in {-2..2})
BU = [
    [ 0,-2,-1,-1, 0, 1, 0],
    [ 0, 0, 0, 0, 0, 1, 1],
    [ 0, 0, 0, 0, 1, 1, 2],
    [ 0, 0, 0, 0, 0, 0, 0],
    [ 0,-1, 0, 0, 0, 0, 0],
]
EU_3 = [
    [ 2,-3, 3,-3, 2,-3, 2],
    [-2, 2, 2, 2, 2,-3,-3],
    [ 1, 0,-2,-2,-3, 3, 3],
    [ 1,-2,-2, 2,-1, 2, 0],
    [-2, 3,-1, 1, 0, 1,-2],
]

# Axis-2 extender (3x7): EV = EV_4 / 4 (exact denominator 4, off-support in {-3..3})
BV = [
    [ 0, 1, 1, 1, 0, 0, 0],
    [ 0, 0, 0, 0, 0,-1, 0],
    [ 0, 1, 0, 0, 0, 0,-1],
]
EV_4 = [
    [ 3,-4,-4,-4, 3, 3, 3],
    [ 0, 0, 1, 3,-1,-4, 1],
    [-3, 4, 3, 1,-2, 1,-4],
]

# Axis-3 extender (3x5): EW = EW_3 / 3 (exact denominator 3, off-support in {-2..2})
BW = [
    [-1,-1, 0, 0, 0],
    [-1, 0, 1, 0, 0],
    [ 0, 0, 0, 0, 0],
]
EW_3 = [
    [ 3,-3, 2,-2, 0],
    [-3, 2,-3, 2, 2],
    [ 0, 1, 1, 0,-2],
]

# Corner-13 vector (length 5): Z = Z_3 / 3
Q_TOT = [1, 0, -1, 0, 0]
Z_3 = [3, -2, 3, -2, -2]


def build_8octant(P: int, Q: int, R: int):
    assert P >= 3 and Q >= 5 and R >= 7 and P % 2 == 1 and Q % 2 == 1 and R % 2 == 1
    A = [[[0] * R for _ in range(Q)] for _ in range(P)]
    Y = [[[sp.Integer(0)] * R for _ in range(Q)] for _ in range(P)]
    for i in range(P):
        for j in range(Q):
            for k in range(R):
                if i < 3 and j < 5 and k < 7:
                    A[i][j][k] = A0[i][j][k]
                    Y[i][j][k] = sp.Rational(Y0_7[i][j][k], 7)
                elif i >= 3 and j < 5 and k < 7:
                    A[i][j][k] = BU[j][k]
                    s = 1 if (i - 3) % 2 == 0 else -1
                    Y[i][j][k] = sp.Rational(s * EU_3[j][k], 3)
                elif i < 3 and j >= 5 and k < 7:
                    A[i][j][k] = BV[i][k]
                    s = 1 if (j - 5) % 2 == 0 else -1
                    Y[i][j][k] = sp.Rational(s * EV_4[i][k], 4)
                elif i < 3 and j < 5 and k >= 7:
                    A[i][j][k] = BW[i][j]
                    s = 1 if (k - 7) % 2 == 0 else -1
                    Y[i][j][k] = sp.Rational(s * EW_3[i][j], 3)
                elif i >= 3 and j < 5 and k >= 7:
                    A[i][j][k] = -Q_TOT[j]
                    s = 1 if ((i - 3) + (k - 7)) % 2 == 0 else -1
                    Y[i][j][k] = sp.Rational(s * Z_3[j], 3)
    return A, Y


def cyclotomic_powers(m: int):
    x = sp.Symbol("x")
    phi_poly = sp.Poly(sp.cyclotomic_poly(m, x), x, domain="ZZ")
    d = phi_poly.degree()
    coeffs = [int(c) for c in phi_poly.all_coeffs()]
    powers = []
    vec = [0] * d
    vec[0] = 1
    for _ in range(m):
        powers.append(vec[:])
        top = vec[-1]
        nxt = [0] + vec[:-1]
        if top != 0:
            for j in range(d):
                nxt[j] -= top * coeffs[d - j]
        vec = nxt
    return powers, d


def verify_Q_zeta_2PQR(P: int, Q: int, R: int):
    A, Y = build_8octant(P, Q, R)
    m_odd = P * Q * R
    m = 2 * m_odd
    powers, d = cyclotomic_powers(m)
    assert d == (P - 1) * (Q - 1) * (R - 1)
    assert powers[m_odd] == [-1] + [0] * (d - 1)

    invP = pow(m_odd // P, -1, P)
    invQ = pow(m_odd // Q, -1, Q)
    invR = pow(m_odd // R, -1, R)

    def exp_to_box(t: int):
        if t % 2 == 0:
            s, e = 1, (t // 2) % m_odd
        else:
            s, e = -1, ((t - m_odd) // 2) % m_odd
        return s, (e * invP) % P, (e * invQ) % Q, (e * invR) % R

    y_pb = []
    for t in range(d):
        s, i, j, k = exp_to_box(t)
        y_pb.append(s * Y[i][j][k])

    tight = []
    expected_iv = []
    max_off = sp.Integer(0)
    for t in range(m):
        val = sum(powers[t][j] * y_pb[j] for j in range(d))
        s, i, j, k = exp_to_box(t)
        assert val == s * Y[i][j][k]
        assert abs(val) <= 1
        if val == 1:
            tight.append(t)
            expected_iv.append(s * A[i][j][k])
        elif val > max_off:
            max_off = val

    for j in range(d):
        assert sum(c * powers[t][j] for t, c in zip(tight, expected_iv)) == 0
    DM = DomainMatrix([[QQ(powers[t][j]) for t in tight] for j in range(d)], (d, len(tight)), QQ)
    rk = DM.rank()
    assert rk == len(tight) - 1
    g_iv = 0
    for c in expected_iv:
        g_iv = gcd(g_iv, abs(c))
    assert g_iv == 1
    pos_e = [c for c in expected_iv if c > 0 and c % 2 == 0]
    neg_e = [c for c in expected_iv if c < 0 and c % 2 == 0]
    assert pos_e and neg_e and sum(expected_iv) == 0
    odd_cnt = sum(abs(c) % 2 for c in expected_iv)
    assert odd_cnt % 2 == 0
    h = odd_cnt // 2
    alpha_num = [0] * d
    for t, c in zip(tight, expected_iv):
        if c % 2 != 0:
            for j in range(d):
                alpha_num[j] += powers[t][j]
    assert all(v % 2 == 0 for v in alpha_num)
    alpha = [v // 2 for v in alpha_num]
    assert sum(alpha[j] * y_pb[j] for j in range(d)) == h
    return {
        "m": m,
        "factorization": f"2*{P}*{Q}*{R}",
        "kind": "8-octant",
        "phi": d,
        "|S|": len(tight),
        "rank": rk,
        "h": h,
        "pos_even": len(pos_e),
        "neg_even": len(neg_e),
        "max_off": str(max_off),
        "verified": True,
    }, y_pb, tight


def verify_lifted(m: int, y_pb, tight, factorization: str, kind: str):
    powers, d = cyclotomic_powers(m)
    assert len(y_pb) == d
    vals = [sum(powers[t][j] * y_pb[j] for j in range(d)) for t in range(m)]
    assert max(vals) == 1 and min(vals) >= -1
    got_tight = [t for t, v in enumerate(vals) if v == 1]
    assert got_tight == sorted(tight)
    DM = DomainMatrix([[QQ(powers[t][j]) for t in got_tight] for j in range(d)], (d, len(got_tight)), QQ)
    rk = DM.rank()
    assert rk == len(got_tight) - 1
    ns = DM.nullspace()
    assert ns.shape[0] == 1
    row = [sp.Rational(int(ns[0, j].element.numerator), int(ns[0, j].element.denominator)) for j in range(len(got_tight))]
    lcm_d = 1
    for v in row:
        lcm_d = lcm_d * int(sp.fraction(v)[1]) // gcd(lcm_d, int(sp.fraction(v)[1]))
    iv = [int(v * lcm_d) for v in row]
    g_iv = 0
    for c in iv:
        g_iv = gcd(g_iv, abs(c))
    iv = [c // g_iv for c in iv]
    pos_e = [c for c in iv if c > 0 and c % 2 == 0]
    neg_e = [c for c in iv if c < 0 and c % 2 == 0]
    if len(pos_e) > len(neg_e):
        iv = [-c for c in iv]
        pos_e = [c for c in iv if c > 0 and c % 2 == 0]
        neg_e = [c for c in iv if c < 0 and c % 2 == 0]
    assert pos_e and neg_e and sum(iv) == 0
    odd_cnt = sum(abs(c) % 2 for c in iv)
    h = odd_cnt // 2
    alpha_num = [0] * d
    for t, c in zip(got_tight, iv):
        if c % 2 != 0:
            for j in range(d):
                alpha_num[j] += powers[t][j]
    assert all(v % 2 == 0 for v in alpha_num)
    alpha = [v // 2 for v in alpha_num]
    assert sum(alpha[j] * y_pb[j] for j in range(d)) == h
    max_off = max(v for v in vals if v < 1)
    return {
        "m": m,
        "factorization": factorization,
        "kind": kind,
        "phi": d,
        "|S|": len(got_tight),
        "rank": rk,
        "h": h,
        "pos_even": len(pos_e),
        "neg_even": len(neg_e),
        "max_off": str(max_off),
        "verified": True,
    }


def free_sum_lift(y_pb_base, tight_base, r: int):
    """For m1 = r * k with rad(r) | k, Phi_{m1}(x) = Phi_k(x^r), so Z[zeta_{m1}] = (+) _{j=0}^{r-1} zeta_{m1}^j Z[zeta_k]."""
    d_base = len(y_pb_base)
    y_pb = [y_pb_base[idx // r] if idx % r == 0 else sp.Integer(0) for idx in range(r * d_base)]
    tight = [r * t for t in tight_base]
    return y_pb, tight


def main():
    results = []
    y_pb_210, tight_210 = None, None

    # 1. Seven direct 8-octant even square-free triples (covering base, 1-axis, 2-axis, all 3 axes + Octant 8, and P,Q,R >= 7)
    for P, Q, R in [(3, 5, 7), (3, 5, 11), (3, 5, 13), (3, 7, 11), (5, 7, 11), (5, 7, 13), (7, 11, 13)]:
        rec, y_pb, tight = verify_Q_zeta_2PQR(P, Q, R)
        if (P, Q, R) == (3, 5, 7):
            y_pb_210, tight_210 = y_pb, tight
        results.append(rec)
        print("PASS", rec)

    # 2. Free-sum prime-power lifts from C_210 (r = 2, 3, 5, 6 -> C_420, C_630, C_1050, C_1260)
    for r, fact, kind in [
        (2, "2^2*3*5*7", "free-sum lift (even prime power 2^2)"),
        (3, "2*3^2*5*7", "free-sum lift (odd prime power 3^2)"),
        (5, "2*3*5^2*7", "free-sum lift (odd prime power 5^2)"),
        (6, "2^2*3^2*5*7", "free-sum lift (mixed prime powers 2^2*3^2)"),
    ]:
        y_l, t_l = free_sum_lift(y_pb_210, tight_210, r)
        rec = verify_lifted(210 * r, y_l, t_l, fact, kind)
        results.append(rec)
        print("PASS", rec)

    # 3. Tensor lift to 4 odd primes: C_2310 = C_{2*3*5*7*11}
    inv11 = pow(11, -1, 210)
    inv210 = pow(210, -1, 11)
    powers_210, _ = cyclotomic_powers(210)
    y_210_all = [sum(powers_210[u][j] * y_pb_210[j] for j in range(48)) for u in range(210)]
    y_pb_2310 = [
        y_210_all[(t * inv11) % 210] * (sp.Integer(1) if (t * inv210) % 11 == 0 else sp.Rational(-1, 10))
        for t in range(480)
    ]
    tight_2310 = [t for t in range(2310) if (t * inv210) % 11 == 0 and (t * inv11) % 210 in set(tight_210)]
    rec_2310 = verify_lifted(2310, y_pb_2310, tight_2310, "2*3*5*7*11", "tensor lift (4 odd primes)")
    results.append(rec_2310)
    print("PASS", rec_2310)

    out_path = Path(__file__).parent / "even_verification_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL {len(results)}/{len(results)} ZERO-FLOAT Q(zeta_m) EVEN VERIFICATIONS PASSED! Saved {out_path}")


if __name__ == "__main__":
    main()
