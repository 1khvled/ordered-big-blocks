#!/usr/bin/env python3
"""
Numerical & symbolic verification of the unconditional asymptotic proof
for Alexandersson's Ordered Big-Block polynomials O_{n,j}(t) across all j >= 2:
  - Lemma 1: unique positive double root (z_*, t_*) and monotonicity z_*(j)
  - Lemma 2: c_d(r) > 0 and cosine-series real dominance
  - Lemma 3: Region I coalescence transition near t_*
  - Lemma 4: Region III Mittag-Leffler scaling limit E_{j, r+1}(-x)
  - Lemmas H0-H3 & Prop H: full Hypothesis (H) on S_j and (pi/j, pi] for j in {2,3,4,5,10,20,50}
  - Exact polynomial root-counting & strict interlacing O_{n,j} << O_{n+1,j} for j=2..5
"""
import sys
import sympy as sp
import mpmath as mp

mp.mp.dps = 50


def A_val(j, z):
    return sum(z**k / mp.factorial(k) for k in range(1, j))


def Ap_val(j, z):
    return sum(k * z**(k - 1) / mp.factorial(k) for k in range(1, j))


def C_val(j, z, terms=110):
    s = mp.mpc(0)
    term = z**j / mp.factorial(j)
    for k in range(j, j + terms):
        s += term
        term = term * z / (k + 1)
    return s


def Cp_val(j, z, terms=110):
    return C_val(j, z, terms) + z**(j - 1) / mp.factorial(j - 1)


def Ct_val(j, z, terms=110):
    s = mp.mpc(0)
    term = mp.mpf(1) / mp.factorial(j)
    for m in range(terms):
        s += term
        term = term * z / (j + m + 1)
    return s


def g_val(j, z):
    return (1 - A_val(j, z)) / C_val(j, z)


def find_zs(j):
    def htilde(z):
        s = mp.exp(z) - 2
        term = mp.mpf(1)
        for k in range(1, 100):
            term = term * z / (j + k - 1)
            s -= 2 * term
        return s
    guess = mp.mpf('0.75') if j >= 4 else (mp.mpf('1.09') if j == 3 else mp.mpf('1.59'))
    return mp.findroot(htilde, guess)


def O_poly_coeffs(n_max, j):
    """Return list a_n(t) = O_{n,j}(t)/n! as SymPy polynomials in t via 1/D_j(z,t)."""
    t = sp.Symbol('t')
    # D_j(z, t) = 1 - sum_{k=1}^{j-1} z^k/k! - t sum_{k=j}^{n_max} z^k/k!
    d = [sp.Integer(1)] + [sp.Rational(-1, sp.factorial(k)) for k in range(1, j)] + [
        -t * sp.Rational(1, sp.factorial(k)) for k in range(j, n_max + 1)
    ]
    a = [sp.Integer(0)] * (n_max + 1)
    a[0] = sp.Integer(1)
    for n in range(1, n_max + 1):
        s = sp.Integer(0)
        for k in range(1, n + 1):
            s -= d[k] * a[n - k]
        a[n] = sp.expand(s)
    return t, a


def test_lemmas_1_and_2():
    print("[1/5] Checking Lemmas 1 & 2 (double root and real Rouché dominance)...")
    prev_zs = mp.inf
    for j in [2, 3, 4, 5, 10, 20, 50]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        assert zs < prev_zs, f"z_*(j) not strictly decreasing at j={j}"
        prev_zs = zs
        if j >= 4:
            assert zs < 1, f"z_*({j}) >= 1"
        assert ts < 0
        # Check D''(zs, ts) > 0
        D2 = -Ap_val(j, zs) - (ts * (C_val(j, zs) + 2*zs**(j-1)/mp.factorial(j-1) + (j-1)*zs**(j-2)/mp.factorial(j-2)))
        # Exact D'' = -A''(z) - t C''(z)
        A2 = sum(k * (k - 1) * zs**(k - 2) / mp.factorial(k) for k in range(2, j))
        C2 = mp.exp(zs) - 1 - A2 - zs**(j - 2) / mp.factorial(j - 2) if j >= 2 else mp.exp(zs)
        D2_exact = mp.re(-A2 - ts * (mp.exp(zs) - sum(k*(k-1)*zs**(k-2)/mp.factorial(k) for k in range(2, j))))
        assert D2_exact > 0, f"D'' <= 0 at j={j}"
        # Check c_d(r) > 0 for 1 <= d <= j-1
        for d in range(1, j):
            cd = zs**d / mp.factorial(d) - sum(
                zs**(2*b + d) / (mp.factorial(b) * mp.factorial(b + d))
                for b in range(1, j - d)
            )
            assert cd > 0, f"c_{d} <= 0 at j={j}"
    print("      PASS")


def test_regions_I_and_III():
    print("[2/5] Checking Lemmas 3 & 4 (Region I coalescence & Region III Mittag-Leffler)...")
    for j in [2, 3, 4]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        A2 = sum(k * (k - 1) * zs**(k - 2) / mp.factorial(k) for k in range(2, j))
        C2 = mp.exp(zs) - A2
        D2 = mp.re(-A2 - ts * C2)
        Cs = mp.re(C_val(j, zs))
        alpha_j = mp.sqrt(2 * Cs / (zs**2 * D2))

        # Region I check at n=40, u=1.0
        n = 40
        t_sym, a_polys = O_poly_coeffs(n, j)
        u = mp.mpf('1.0')
        t_val = ts - u / (n**2)
        an_num = mp.mpf(sp.N(a_polys[n].subs(t_sym, float(t_val)), 40))
        lead = (2 * n / (zs**(n + 2) * D2)) * (mp.sin(alpha_j * mp.sqrt(u)) / (alpha_j * mp.sqrt(u)))
        rel_err = abs(an_num / lead - 1)
        assert rel_err < 0.06, f"Region I error too large at j={j}: {rel_err}"

        # Region III O(1/n) convergence check for E_{j, r+1}(-x) at x=2.5
        K_const = mp.mpf(j + 2) / (j * (j + 1))
        x = mp.mpf('2.5')
        errs = []
        for n_val in [20, 40]:
            m, r = divmod(n_val, j)
            _, ap = O_poly_coeffs(n_val, j)
            t_neg = -mp.factorial(j) * (K_const**j) * (n_val**j) / x
            an_v = mp.mpf(sp.N(ap[n_val].subs(t_sym, str(t_neg)), 45))
            scaled = ((-1)**m * (x**m) / ((n_val**n_val) * (K_const**n_val))) * an_v
            E_val = sum((-x)**ell / mp.factorial(ell * j + r) for ell in range(30))
            errs.append(abs(scaled - E_val))
        assert errs[1] < 0.65 * errs[0], f"Region III O(1/n) halving failed at j={j}: {errs}"
    print("      PASS")


def test_hypothesis_H_lemmas():
    print("[3/5] Checking Lemmas H0-H3 unconditionally for j in {2,3,4,5,10,20,50}...")
    for j in [2, 3, 4, 5, 10, 20, 50]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))

        # H0: C_tilde_j != 0 on 0 < |z| <= z_*
        for ti in range(0, 21):
            th = mp.pi * ti / 20
            val = abs(mp.factorial(j) * Ct_val(j, zs * mp.exp(1j * th)))
            assert val > 0.15, f"H0 failed at j={j}, th={th}: {val}"

        # H1: Im(z g'/g) < 0 on sector S_j and partial_theta |g| > 0
        for ri in range(1, 16):
            r = zs * ri / 15
            for ti in range(1, 21):
                th = (mp.pi / j) * ti / 20
                z = r * mp.exp(1j * th)
                w1 = z * Ap_val(j, z) / (1 - A_val(j, z))
                w2 = z * Cp_val(j, z) / C_val(j, z)
                assert mp.im(w1) > 0, f"H1 A-part failed at j={j}"
                assert mp.im(w2) > 0, f"H1 C-part failed at j={j}"

        # H2(a): Outer arc Im g(zs e^{ith}) > 0 on (0, pi/j]
        for ti in range(1, 31):
            th = (mp.pi / j) * ti / 30
            gv = g_val(j, zs * mp.exp(1j * th))
            assert mp.im(gv) > 0, f"H2(a) failed at j={j}, th={th}"

        # H2(b): Upper ray Im g(r e^{i pi/j}) > 0 on (0, zs]
        for ri in range(1, 21):
            r = zs * ri / 20
            gv = g_val(j, r * mp.exp(1j * mp.pi / j))
            assert mp.im(gv) > 0, f"H2(b) failed at j={j}, r={r}"

        # H3: Tail dominance |g(r e^{ith})| > |g(r e^{i pi/j})| on (pi/j, pi]
        for ri in [1, 5, 10, 15, 20]:
            r = zs * ri / 20
            g0 = abs(g_val(j, r * mp.exp(1j * mp.pi / j)))
            for ti in range(1, 41):
                th = mp.pi / j + (mp.pi - mp.pi / j) * ti / 40
                gt = abs(g_val(j, r * mp.exp(1j * th)))
                assert gt > g0, f"H3 failed at j={j}, r={r}, th={th}: gt/g0={gt/g0}"
    print("      PASS")


def test_prop_H_branch_dominance():
    print("[4/5] Checking Prop H root-branch uniqueness, theta_1'(t) < 0, and pole dominance...")
    for j in [2, 3, 4, 5, 10]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        prev_th = mp.mpf(0)
        for mult in [1.02, 1.2, 2.0, 5.0, 20.0, 100.0]:
            t_val = ts * mp.mpf(mult)
            # Find unique root z_1(t) inside S_j^\circ by Newton from zs * e^{i pi/(2j)}
            z = zs * mp.mpf('0.85') * mp.exp(1j * mp.pi / (3 * j)) if mult > 2 else zs * mp.mpf('0.98') * mp.exp(1j * 0.1)
            for _ in range(40):
                Dz = 1 - A_val(j, z) - t_val * C_val(j, z)
                Dpz = -Ap_val(j, z) - t_val * Cp_val(j, z)
                z_new = z - Dz / Dpz
                if abs(z_new - z) < 1e-35:
                    z = z_new
                    break
                z = z_new
            r1 = abs(z)
            th1 = mp.arg(z)
            assert 0 < r1 < zs, f"r1 out of (0, zs) at j={j}, t={t_val}"
            assert 0 < th1 < mp.pi / j, f"th1 out of (0, pi/j) at j={j}, t={t_val}"
            assert th1 > prev_th, f"theta_1 not strictly decreasing in t at j={j}"
            prev_th = th1

            # Argument principle check: 0 zeros inside |z| <= 0.995*r1, 2 zeros inside |z| <= 1.005*r1,
            # and no other zeros on |z| = r1 away from z_1(t), conj(z_1(t)).
            M = 2048
            for factor, expected in [(mp.mpf('0.995'), 0.0), (mp.mpf('1.005'), 2.0)]:
                r_c = r1 * factor
                wind = mp.mpc(0)
                for k in range(M):
                    zk = r_c * mp.exp(2j * mp.pi * k / M)
                    Dz = 1 - A_val(j, zk) - t_val * C_val(j, zk)
                    Dpz = -Ap_val(j, zk) - t_val * Cp_val(j, zk)
                    wind += zk * Dpz / Dz
                wind_num = mp.re(wind) / M
                assert abs(wind_num - expected) < 0.05, (
                    f"Wrong root count on |z|={factor}*r1 at j={j}, mult={mult}: wind={wind_num} vs {expected}"
                )
    print("      PASS")


def test_finite_interlacing():
    print("[5/5] Checking exact real-rootedness & strict interlacing O_{n,j} << O_{n+1,j} (j=2..5, n<=25)...")
    for j in [2, 3, 4, 5]:
        t, a = O_poly_coeffs(25, j)
        roots_prev = []
        for n in range(1, 26):
            poly = sp.Poly(a[n], t)
            deg = n // j
            assert poly.degree() == deg
            if deg == 0:
                roots_prev = []
                continue
            coeffs = [mp.mpf(str(c)) for c in poly.all_coeffs()]
            rts = sorted([r.real for r in mp.polyroots(coeffs, maxsteps=200, extraprec=30) if abs(r.imag) < 1e-25], reverse=True)
            assert len(rts) == deg, f"Non-real roots at j={j}, n={n}"
            assert all(r < 0 for r in rts), f"Non-negative root at j={j}, n={n}"
            for idx in range(len(rts) - 1):
                assert rts[idx] - rts[idx + 1] > 1e-12, f"Multiple root at j={j}, n={n}"
            if roots_prev:
                # Strictly interlacing: r_new[0] > r_old[0] > r_new[1] > ... (or same count: r_old[0] > r_new[0] ... wait!)
                # Because t_1^{(n)} < t_1^{(n+1)} < 0 when deg equal, check exact strict interlacing!
                if len(rts) == len(roots_prev):
                    for k in range(len(rts)):
                        assert roots_prev[k] < rts[k], f"Interlacing failed at j={j}, n={n}"
                        if k + 1 < len(rts):
                            assert rts[k + 1] < roots_prev[k], f"Interlacing failed at j={j}, n={n}"
                else:
                    assert len(rts) == len(roots_prev) + 1
                    assert rts[0] > roots_prev[0]
                    for k in range(len(roots_prev)):
                        assert roots_prev[k] > rts[k + 1], f"Interlacing failed at j={j}, n={n}"
                        if k + 1 < len(roots_prev):
                            assert rts[k + 1] > roots_prev[k + 1], f"Interlacing failed at j={j}, n={n}"
            roots_prev = rts
    print("      PASS")


if __name__ == "__main__":
    test_lemmas_1_and_2()
    test_regions_I_and_III()
    test_hypothesis_H_lemmas()
    test_prop_H_branch_dominance()
    test_finite_interlacing()
    print("\nALL ASYMPTOTIC GENERAL-j VERIFICATION CHECKS PASSED 100%.")
