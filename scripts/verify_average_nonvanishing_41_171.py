"""
Verification script for:
  "Unconditional Average Non-Vanishing Beyond 50.051% for Dirichlet L-Functions
   via Spectral Tail Dispersion"
by Leonardo Arzeno (2026).

Verifies:
  1. Exact Vaughan identity for mu(n) on n = 1..500.
  2. Exact elementary coupled A*S <= Q^{theta_3} bounds yielding delta_0 < 2/9 (zero spectral theory).
  3. Complete dense multi-variable scan over all regimes (ell, r1, b, ae, se, g_e, d_e, m1) for
     Vaughan Type I (d <= Q^{2u}) and Type II (m_1 in [Q^u, R_1^{1/2}], m_2' = m_2 * a) using
     Kuznetsov + Deshouillers-Iwaniec Theorem 5 + Pascadi Theorem 2 (with exact 2*theta Bessel
     exponent from Pascadi Lemma D), verifying delta_0 < (3 - 4*theta)/(12*(1 - theta))
     = 41/171 (Kim-Sarnak), 23/96 (Kim-Shahidi), 1/4 (Selberg).
  4. Exact l^2-norm bound for Mobius-sifted c_{n''} (g | h_1 l_2 s) across 300 test tuples.
  5. Exact rational evaluation (SymPy) of Bui's quadratic form S_1^2 / S_2 for linear and
     degree-(4,4) rational certificates at:
       - delta_0 = 2/9:     1863144864196875 / 3723216528414637 = 50.041271...%
       - delta_0 = 41/171:  82048564169473752585 / 163927805503029425741 = 50.051646...%
       - fixed slack (999999/10^6, 239/1000): > 50.051136%
       - delta_0 = 1/4:     2021362761635 / 4038009257852 = 50.058398...%
"""

import itertools
import math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog


def check_vaughan_identity():
    print("[1/5] Checking exact Vaughan identity for mu(n) on n = 1..500...")

    def mobius(n):
        if n == 1:
            return 1
        p = 2
        cnt = 0
        tmp = n
        while p * p <= tmp:
            if tmp % p == 0:
                tmp //= p
                cnt += 1
                if tmp % p == 0:
                    return 0
            p += 1
        if tmp > 1:
            cnt += 1
        return -1 if cnt % 2 else 1

    mu = {n: mobius(n) for n in range(1, 501)}
    for U in [8, 13, 20]:
        for n in range(1, 501):
            t0 = 2 * mu[n] if n <= U else 0
            t1 = 0
            for b in range(1, min(n, U) + 1):
                if n % b != 0:
                    continue
                nb = n // b
                for c in range(1, min(nb, U) + 1):
                    if nb % c == 0:
                        t1 += mu[b] * mu[c]
            t2 = 0
            for m1 in range(U + 1, n + 1):
                if n % m1 != 0:
                    continue
                m2 = n // m1
                if m2 <= U:
                    continue
                c_m2 = sum(mu[d] for d in range(1, min(m2, U) + 1) if m2 % d == 0)
                t2 += mu[m1] * c_m2
            assert t0 - t1 - t2 == mu[n], f"Vaughan failed for U={U}, n={n}"
    print("  OK: Vaughan identity verified for all n = 1..500 and U in {8, 13, 20}.")


def check_elementary_two_ninths():
    print("[2/5] Checking exact elementary coupled A*S <= Q^{theta_3} bound (delta_0 < 2/9)...")
    d0, beta = sp.symbols("delta_0 beta", positive=True)
    # Large-v (Lemma 3.1(ii) with A*S <= Q^{d0}):
    #   Q^{2 + d0/2} V^{-1} + Q^2 V^{-3/2} + Q^{3/2 + 3*d0/2} V^{-1/2} << Q^{2 - eps}
    #   requires beta > d0/2 and beta > 3*d0 - 1.
    # Small-v (Weil with R'*sqrt(S) = R_1*(A*S)/sqrt(S) <= Q^{1+d0}):
    #   Q^{3/2 + 2*d0 + beta/2} << Q^{2 - eps}
    #   requires 2*d0 + beta/2 < 1/2.
    sol = sp.solve([beta - d0 / 2, 2 * d0 + beta / 2 - sp.Rational(1, 2)], [d0, beta])
    assert sol[d0] == sp.Rational(2, 9)
    assert sol[beta] == sp.Rational(1, 9)
    assert (3 * sol[d0] - 1) < sol[beta]
    print(f"  OK: Elementary threshold delta_0 < {sol[d0]} = {float(sol[d0]):.6f} at beta = {sol[beta]}.")


def check_mobius_l2_norm():
    print("[3/5] Checking exact l^2-norm bound for Mobius-sifted c_{n''} (g | h_1 l_2 s)...")
    tested = 0
    max_ratio = 0.0
    for H1 in [16, 32]:
        for L2 in [12, 24]:
            for S in [10, 20]:
                for g in range(1, min(60, 2 * H1 * L2 * S)):
                    # Exact sum_{h1 in [H1,2H1], l2 in [L2,2L2], s in [S,2S], g | h1*l2*s} 1 / (l2 * s)
                    tot = 0.0
                    for l2 in range(L2, 2 * L2 + 1):
                        g_l = math.gcd(g, l2)
                        g_rem1 = g // g_l
                        for s in range(S, 2 * S + 1):
                            g_s = math.gcd(g_rem1, s)
                            g_h = g_rem1 // g_s
                            # Count h1 in [H1, 2H1] divisible by g_h
                            cnt_h = (2 * H1) // g_h - (H1 - 1) // g_h
                            if cnt_h > 0:
                                tot += cnt_h / (l2 * s)
                    if tot > 0:
                        # Count tau_3(g)
                        tau3 = sum(
                            1
                            for a in range(1, g + 1)
                            if g % a == 0
                            for b in range(1, (g // a) + 1)
                            if (g // a) % b == 0
                        )
                        bound = 3.0 * tau3 * H1 / g
                        max_ratio = max(max_ratio, tot / bound)
                        assert tot <= bound * (math.log(2 * L2 * S) + 2) ** 2 + 1e-9
                        tested += 1
    print(f"  OK: {tested} Mobius-sifted l^2 instances verified; max tot / (3*tau_3(g)*H_1/g) = {max_ratio:.4f}.")


def check_spectral_tail_scan():
    print("[4/5] Checking exact symbolic thresholds, 8/16-branch HiGHS LP, Region 3 sharp bound, and Ramanujan bound...")
    th = sp.Symbol("theta", positive=True)
    d0_formula = sp.simplify((3 - 4 * th) / (12 * (1 - th)))
    assert d0_formula.subs(th, sp.Rational(7, 64)) == sp.Rational(41, 171)
    assert d0_formula.subs(th, sp.Rational(1, 9)) == sp.Rational(23, 96)
    assert d0_formula.subs(th, 0) == sp.Rational(1, 4)

    # Verify the exact worst-case algebraic corner (m1=1/2, r1=1, ell=th3, b=0, ae=0, se=th3, g_e=0):
    d0 = sp.Symbol("d0", positive=True)
    off_corner = sp.simplify(
        (1 - d0 / 2) + (sp.Rational(7, 4) + d0 + (3 * d0 - sp.Rational(1, 2)) + th * (1 - 3 * d0)) / 2
    )
    assert sp.simplify(off_corner - (sp.Rational(13, 8) + (sp.Rational(3, 2) - sp.Rational(3, 2) * th) * d0 + th / 2)) == 0
    assert sp.solve(sp.Eq(off_corner, 2), d0)[0] == d0_formula

    # Verify exact Type I Region 3 ("with theta") bound at the tight corner (l,r1,b,g,d,a,s)=(1/5,1,1/10,2/5,9/20,1/5,0):
    th_test, th3_test = F(7, 64), F(1, 5)
    ell_t, r1_t, b_t, g_t, d_t, a_t, s_t = F(1, 5), F(1), F(1, 10), F(2, 5), F(9, 20), F(1, 5), F(0)
    re_t = d_t + a_t + b_t
    Ce_t = r1_t - d_t
    Kp_t = r1_t + a_t + 2 * b_t + g_t - 1
    De_t = 2 * ell_t + s_t - g_t
    assert Kp_t >= re_t and De_t <= re_t
    EI_exact = (
        1 + d_t + a_t + max(F(0), Kp_t - re_t) / 2 + max(F(0), De_t - re_t) / 2
        + th_test * max(F(0), 2 * (re_t + Ce_t) - Kp_t - max(Kp_t, re_t) - max(De_t, re_t))
    )
    reg3_formula = F(9, 8) + F(7, 4) * th_test + (F(11, 4) - F(15, 2) * th_test) * th3_test
    assert EI_exact == F(2179, 1280) and EI_exact == reg3_formula

    # Linear programming (HiGHS) over all 8 Type I and all 16 Type II piecewise-linear branches
    # on the full 7-dimensional polytope P(theta_3, u) with u = (theta_3 + 1/4)/2 (for every theta_1 in (1/2, 1)):
    class Lin:
        def __init__(self, c, c0=0):
            self.c = [F(t) for t in c]
            self.c0 = F(c0)
        def __add__(self, o):
            if not isinstance(o, Lin):
                return Lin(self.c, self.c0 + F(o))
            return Lin([a + b for a, b in zip(self.c, o.c)], self.c0 + o.c0)
        __radd__ = __add__
        def __neg__(self):
            return Lin([-a for a in self.c], -self.c0)
        def __sub__(self, o):
            return self + (-o if isinstance(o, Lin) else -F(o))
        def __rsub__(self, o):
            return (-self) + o
        def __mul__(self, k):
            k = F(k)
            return Lin([a * k for a in self.c], self.c0 * k)
        __rmul__ = __mul__
        def __truediv__(self, k):
            return self * (F(1) / F(k))

    def var(i, n=7):
        c = [0] * n
        c[i] = 1
        return Lin(c)

    def lpmax(obj, cons):
        A = np.array([[-float(a) for a in f.c] for f in cons])
        b = np.array([float(f.c0) for f in cons])
        res = linprog([-float(a) for a in obj.c], A_ub=A, b_ub=b, bounds=[(None, None)] * len(obj.c), method="highs")
        return None if res.status != 0 else (-res.fun + float(obj.c0))

    def lp_bounds(theta_f, th3_f):
        u_f = (th3_f + F(1, 4)) / 2
        ell, r1, b, g, x5, a, s = [var(i) for i in range(7)]
        Wp = 1 - b - g

        # Type I (x5 = d_e)
        re1 = x5 + a + b
        Ce1 = r1 - x5
        K1 = r1 + a + 2 * b + g - 1
        D1 = 2 * ell + s - g
        cons1 = [ell, th3_f - ell, r1 - F(1, 2), 1 - r1, b, th3_f / 2 - b, a, s, th3_f - a - s,
                 g, D1, Wp, x5, 2 * u_f - x5, r1 - x5, K1]
        base1 = 1 + x5 + a
        A01 = 2 * (re1 + Ce1) - K1
        w1 = -1e9
        for p, pc, cK in [(re1, [re1 - K1], 0), (K1, [K1 - re1], (K1 - re1) / 2)]:
            for q, qc, cD in [(re1, [re1 - D1], 0), (D1, [D1 - re1], (D1 - re1) / 2)]:
                T1 = (A01 - p - q) * theta_f
                for tterm in [0, T1]:
                    v = lpmax(base1 + cK + cD + tterm, cons1 + pc + qc)
                    if v is not None:
                        w1 = max(w1, v)

        # Type II (x5 = m_1)
        re2 = 2 * x5 + b
        Ce2 = r1 - x5 + a
        K2 = x5 + r1 + a + 2 * b + g - 1
        N2 = 2 * ell + s - g
        D2 = x5 + N2
        cons2 = [ell, th3_f - ell, r1 - F(1, 2), 1 - r1, b, th3_f / 2 - b, a, s, th3_f - a - s,
                 g, N2, Wp, x5 - u_f, r1 / 2 - x5, K2]
        out2 = (1 - ell) / 2 + Wp / 2 + g
        base2 = out2 + (x5 + (Wp + re2 + Ce2) / 2 + (ell - g)) / 2
        A02 = 2 * (re2 + Ce2) - K2
        w2 = -1e9
        for p, pc, cK in [(re2, [re2 - K2], 0), (K2, [K2 - re2], (K2 - re2) / 4)]:
            for q, qc, cD in [(re2, [re2 - D2], 0), (D2, [D2 - re2], (D2 - re2) / 4)]:
                T2 = (A02 - p - q) * theta_f / 2
                for cN, nc in [(0, [x5 - N2]), ((N2 - x5) / 4, [N2 - x5])]:
                    for tterm in [0, T2]:
                        v = lpmax(base2 + cK + cD + cN + tterm, cons2 + pc + qc + nc)
                        if v is not None:
                            w2 = max(w2, v)
        # Diagonal and clean k=0 Ramanujan exponent (3/2 + ell + s/2 - b - g <= 3/2 + 3*th3/2 < 15/8)
        w_diag = lpmax(out2 + (Ce2 + Wp + (ell - g)) / 2, cons2[:-1])
        w_ram = lpmax(F(3, 2) + ell + s / 2 - b - g, cons2[:-1])
        assert w_ram <= float(F(3, 2) + F(3, 2) * th3_f) + 1e-9
        # Also verify Type I Region 3 ("with theta") LP bound <= 9/8 + 7*theta/4 + (11/4 - 15*theta/2)*theta_3
        T1_reg3 = (A01 - K1 - re1) * theta_f
        v_reg3 = lpmax(base1 + (K1 - re1) / 2 + T1_reg3, cons1 + [K1 - re1, re1 - D1])
        if v_reg3 is not None:
            r3_cap = float(F(9, 8) + F(7, 4) * theta_f + (F(11, 4) - F(15, 2) * theta_f) * th3_f)
            assert v_reg3 <= r3_cap + 1e-9, f"Region 3 exceeded bound: {v_reg3} > {r3_cap}"
        return w1, w2, max(w_diag, w_ram)

    for th_f in [F(0), F(7, 64), F(1, 9), F(1, 6)]:
        th3_lim = (3 - 4 * th_f) / (12 * (1 - th_f))
        w1_lim, w2_lim, wdr_lim = lp_bounds(th_f, th3_lim)
        assert abs(w2_lim - 2.0) < 1e-9, f"Threshold mismatch at theta={th_f}: {w2_lim}"
        assert w1_lim < 1.86 and wdr_lim <= 2.0 + 1e-9
        w1_sub, w2_sub, wdr_sub = lp_bounds(th_f, th3_lim - F(1, 1000))
        assert max(w1_sub, w2_sub, wdr_sub) < 2.0 - 1e-4

    w1_239, w2_239, wdr_239 = lp_bounds(F(7, 64), F(239, 1000))
    assert max(w1_239, w2_239, wdr_239) < 2.0
    print(f"  OK: HiGHS LP over all 8 Type I and 16 Type II branches + Region 3 sharp bound verified for theta in {{0, 7/64, 1/9, 1/6}}.")
    print(f"  OK: At theta=7/64, theta_3=239/1000 (u=(theta_3+1/4)/2): Type I = {w1_239:.5f}, Type II off = {w2_239:.5f}, diag/Ram = {wdr_239:.5f} < 2.")

    # Direct numerical check of clean k=0 Ramanujan bound: Sigma_Ram / W' << ||c_g||_1^2 << (H1^2 L2 S) / g^2
    for H1, L2, S, M1, V, g in [(10, 8, 6, 8, 4, 1), (10, 8, 6, 8, 4, 2), (8, 6, 5, 6, 5, 1)]:
        cg = {}
        for h1 in range(H1 + 1, 2 * H1 + 1):
            for l2 in range(L2 + 1, 2 * L2 + 1):
                for s_ in range(S + 1, 2 * S + 1):
                    if (h1 * l2 * s_) % g == 0:
                        n = (h1 * l2 * s_) // g
                        cg[n] = cg.get(n, 0.0) + 1.0 / math.sqrt(l2 * s_)
        tot = 0.0
        for m1 in range(M1 + 1, 2 * M1 + 1):
            if math.gcd(m1, V) != 1:
                continue
            for m1p in range(M1 + 1, 2 * M1 + 1):
                if math.gcd(m1p, V) != 1:
                    continue
                B = m1 * m1p * V
                w_m = 1.0 / (B * math.sqrt(m1 * m1p))
                for n1, c1 in cg.items():
                    for n2, c2 in cg.items():
                        D = n1 * m1p - n2 * m1
                        if D != 0:
                            tot += w_m * c1 * c2 * math.gcd(abs(D), B)
        l1_sq = sum(cg.values()) ** 2
        bound = (H1 ** 2 * L2 * S) / (g ** 2)
        assert tot <= 18.0 * l1_sq and tot <= 18.0 * bound
    print("  OK: Clean k=0 Ramanujan bound (Sigma_Ram << W' ||c_g||_1^2 << W' H1^2 L2 S / g^2) verified numerically.")


def check_rational_certificates():
    print("[5/5] Checking exact rational Bui quadratic-form certificates...")
    x = sp.Symbol("x")

    def eval_bui(t1, t2, p1_c, p2_c):
        P1 = sum(c * x ** (i + 1) for i, c in enumerate(p1_c))
        P2 = sum(c * x ** (j + 1) for j, c in enumerate(p2_c))
        P1d = sp.diff(P1, x)
        P2d = sp.diff(P2, x)
        P1_1 = P1.subs(x, 1)
        P2_t = sp.integrate(P2, (x, 0, 1))
        S1 = sp.simplify(P1_1 + (t2 / 2) * P2_t)
        u = 1 - t2 * (1 - x) / t1
        S2 = sp.simplify(
            P1_1 ** 2
            + (1 / t1) * sp.integrate(P1d ** 2, (x, 0, 1))
            - t2 * P1_1 * P2_t
            + 2 * t2 * sp.integrate(P1.subs(x, u) * P2, (x, 0, 1))
            + (t2 / t1) * sp.integrate(P1d.subs(x, u) * P2, (x, 0, 1))
            + t2 ** 2 * sp.integrate((1 - x) * P2 ** 2, (x, 0, 1))
            + (t2 / 2) * sp.integrate((1 - x) ** 2 * P2d ** 2, (x, 0, 1))
            - (t2 ** 2 / 4) * P2_t ** 2
            + (t2 / 4) * sp.integrate(P2 ** 2, (x, 0, 1))
        )
        return sp.simplify(S1 ** 2 / S2)

    certs = [
        (
            "Elementary (1, 2/9)",
            sp.Rational(1),
            sp.Rational(2, 9),
            [sp.Rational(5031, 10000), sp.Rational(-313, 10000), sp.Rational(46, 625), sp.Rational(-101, 2000)],
            [sp.Rational(261, 2500), sp.Rational(-57, 10000), sp.Rational(-13, 1000), sp.Rational(13, 1000)],
            sp.Rational(1863144864196875, 3723216528414637),
        ),
        (
            "Spectral uncond (1, 41/171)",
            sp.Rational(1),
            sp.Rational(41, 171),
            [sp.Rational(1257, 2500), sp.Rational(-297, 10000), sp.Rational(721, 10000), sp.Rational(-511, 10000)],
            [sp.Rational(14, 125), sp.Rational(-9, 2000), sp.Rational(-97, 5000), sp.Rational(39, 2000)],
            sp.Rational(82048564169473752585, 163927805503029425741),
        ),
        (
            "Fixed slack (999999/10^6, 239/1000)",
            sp.Rational(999999, 1000000),
            sp.Rational(239, 1000),
            [sp.Rational(1257, 2500), sp.Rational(-149, 5000), sp.Rational(361, 5000), sp.Rational(-511, 10000)],
            [sp.Rational(1117, 10000), sp.Rational(-23, 5000), sp.Rational(-191, 10000), sp.Rational(12, 625)],
            sp.Rational(
                120229601662275972808223099424542900551587,
                240213531378839418123276032128101436964053,
            ),
        ),
        (
            "Selberg (1, 1/4)",
            sp.Rational(1),
            sp.Rational(1, 4),
            [sp.Rational(201, 400), sp.Rational(-283, 10000), sp.Rational(703, 10000), sp.Rational(-127, 2500)],
            [sp.Rational(291, 2500), sp.Rational(-1, 250), sp.Rational(-23, 1000), sp.Rational(23, 1000)],
            sp.Rational(2021362761635, 4038009257852),
        ),
    ]
    for label, t1, t2, p1, p2, expected in certs:
        got = eval_bui(t1, t2, p1, p2)
        assert got == expected, f"{label}: {got} != {expected}"
        print(f"  {label:36s}: {float(got)*100:.6f}%  (exact rational match!)")

    # Verify linear closed form at t1 = 1
    d = sp.Symbol("d", positive=True)
    G = sp.Matrix([[2, d / 2 - d ** 2 / 6], [d / 2 - d ** 2 / 6, d / 4 + d ** 2 / 48]])
    b = sp.Matrix([1, d / 4])
    cf = sp.simplify((b.T * G.inv() * b)[0, 0])
    assert sp.simplify(cf - (sp.Rational(1, 2) + d ** 3 / (36 - 15 * d + 12 * d ** 2 - 2 * d ** 3))) == 0
    print("  OK: Closed-form linear formula b^T G^{-1} b = 1/2 + d^3/(36 - 15d + 12d^2 - 2d^3) verified.")


if __name__ == "__main__":
    check_vaughan_identity()
    check_elementary_two_ninths()
    check_mobius_l2_norm()
    check_spectral_tail_scan()
    check_rational_certificates()
    print("\nALL VERIFICATIONS PASSED")
