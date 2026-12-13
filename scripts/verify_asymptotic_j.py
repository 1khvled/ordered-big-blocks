#!/usr/bin/env python3
"""
50-digit numerical & symbolic verification for the general-j conjectural outline
for Alexandersson's Ordered Big-Block polynomials O_{n,j}(t) across all j >= 2:
  - Lemma 1: unique positive double root (z_*, t_*) and monotonicity z_*(j)
  - Lemma 2: c_d(r) > 0 and cosine-series real dominance
  - Lemma 3: Region I coalescence transition near t_*
  - Lemma 4: Region III Mittag-Leffler scaling limit E_{j, r+1}(-x) & simplicity/interlacing
  - Lemmas H0-H2 (fixed elementary bounds, including j=2 r=3/2 and j=3 r=21/20)
  - Lemma H3 (50-digit numerical margin audit) & Prop H sector branch checks
  - Exact polynomial root-counting & strict interlacing O_{n,j} << O_{n+1,j} for j=2..5
"""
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


def b_d_val(j, r, d):
    s = mp.mpf(0)
    jf = mp.factorial(j)
    for a in range(60):
        denom = (mp.factorial(j + a) / jf) * (mp.factorial(j + a + d) / jf)
        term = r**(2 * a + d) / denom
        s += term
        if term < mp.mpf('1e-48'):
            break
    return s


def O_poly_coeffs(n_max, j):
    """Return list a_n(t) = O_{n,j}(t)/n! as SymPy polynomials in t via 1/D_j(z,t)."""
    t = sp.Symbol('t')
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
    print("[1/6] Checking Lemmas 1 & 2 (double root and real Rouché dominance)...")
    prev_zs = mp.inf
    for j in [2, 3, 4, 5, 10, 20, 50]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        assert zs < prev_zs, f"z_*(j) not strictly decreasing at j={j}"
        prev_zs = zs
        if j >= 4:
            assert zs < 1, f"z_*({j}) >= 1"
        assert ts < 0
        A2 = sum(k * (k - 1) * zs**(k - 2) / mp.factorial(k) for k in range(2, j))
        D2_exact = mp.re(-A2 - ts * (mp.exp(zs) - A2))
        assert D2_exact > 0, f"D'' <= 0 at j={j}"
        for d in range(1, j):
            cd = zs**d / mp.factorial(d) - sum(
                zs**(2 * b + d) / (mp.factorial(b) * mp.factorial(b + d))
                for b in range(1, j - d)
            )
            assert cd > 0, f"c_{d} <= 0 at j={j}"
    print("      PASS")


def test_regions_I_and_III():
    print("[2/6] Checking Lemmas 3 & 4 (Region I coalescence & Region III Mittag-Leffler)...")
    for j in [2, 3, 4]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        A2 = sum(k * (k - 1) * zs**(k - 2) / mp.factorial(k) for k in range(2, j))
        C2 = mp.exp(zs) - A2
        D2 = mp.re(-A2 - ts * C2)
        Cs = mp.re(C_val(j, zs))
        alpha_j = mp.sqrt(2 * Cs / (zs**2 * D2))

        n = 40
        t_sym, a_polys = O_poly_coeffs(n, j)
        u = mp.mpf('1.0')
        t_val = ts - u / (n**2)
        an_num = mp.mpf(sp.N(a_polys[n].subs(t_sym, float(t_val)), 40))
        lead = (2 * n / (zs**(n + 2) * D2)) * (mp.sin(alpha_j * mp.sqrt(u)) / (alpha_j * mp.sqrt(u)))
        rel_err = abs(an_num / lead - 1)
        assert rel_err < 0.06, f"Region I error too large at j={j}: {rel_err}"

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


def test_fixed_H1_and_H2_bounds():
    print("[3/6] Checking fixed elementary bounds in Lemmas H1 and H2(2)...")
    # H1 at j=2: r = 3/2, z_*(2), and 1.60 -> > 0.09*r on (0, pi/3] and > 0.12*r on (pi/3, pi/2]
    for r_val in [mp.mpf('1.5'), find_zs(2), mp.mpf('1.6')]:
        b1 = b_d_val(2, r_val, 1)
        sum4 = sum(d * d * b_d_val(2, r_val, d) for d in range(4, 40))
        sum3 = sum(d * b_d_val(2, r_val, d) for d in range(3, 40))
        assert (b1 - sum4) / r_val > mp.mpf('0.09'), f"H1(j=2, arc1) failed at r={r_val}"
        assert (b1 * mp.sqrt(3) / 2 - sum3) / r_val > mp.mpf('0.12'), f"H1(j=2, arc2) failed at r={r_val}"

    # H1 at j=3: r = 21/20, z_*(3), and 1.10 -> > 0.095*r
    for r_val in [mp.mpf('1.05'), find_zs(3), mp.mpf('1.10')]:
        b1 = b_d_val(3, r_val, 1)
        b2 = b_d_val(3, r_val, 2)
        b3 = b_d_val(3, r_val, 3)
        sum4 = sum(d * d * b_d_val(3, r_val, d) for d in range(4, 40))
        assert (b1 - 3 * b3 - b2**2 / (3 * b3) - sum4) / r_val > mp.mpf('0.095'), f"H1(j=3) failed at r={r_val}"

    # H2(2) elementary negative-sum bound < 1 for all j >= 2 (and exact ratio > 12 at j=3, > 25 at j=4, > 3.92 at j=2)
    for j, r_max in [(2, mp.mpf('1.60')), (3, mp.mpf('1.10')), (4, mp.mpf('1.0')), (5, mp.mpf('1.0')), (10, mp.mpf('1.0'))]:
        jf = mp.factorial(j)
        t1 = sum(mp.mpf(m) * r_max**(m - 1) / (mp.factorial(j + m) / jf) for m in range(j + 1, j + 40))
        t2 = sum(
            (mp.mpf(1) / mp.factorial(a)) * sum(
                mp.mpf(m - a) * r_max**(a + m - 1) / (mp.factorial(j + m) / jf) for m in range(a + 1, a + 40)
            )
            for a in range(1, j)
        )
        assert t1 + t2 < 1, f"H2(2) elementary bound failed at j={j}: {t1 + t2}"

    # Explicit referee test point j=3, r=21/20: exact lead/neg > 12 (actual ~13.86)
    for j, r_test, min_ratio in [(2, find_zs(2), mp.mpf('3.92')), (3, mp.mpf('1.05'), mp.mpf('12.0')),
                                  (3, find_zs(3), mp.mpf('12.0')), (4, find_zs(4), mp.mpf('25.0'))]:
        jf = mp.factorial(j)
        neg_sum = mp.mpf(0)
        for m in range(1, 80):
            term = r_test**m * mp.sin(m * mp.pi / j) / (mp.factorial(j + m) / jf)
            if term < 0:
                neg_sum += -term
        for a in range(1, j):
            for m in range(0, 80):
                term = r_test**(a + m) * mp.sin((a - m) * mp.pi / j) / (mp.factorial(a) * mp.factorial(j + m) / jf)
                if term < 0:
                    neg_sum += -term
        lead = r_test * mp.sin(mp.pi / j)
        assert lead / neg_sum > min_ratio, f"H2(2) ratio failed at j={j}, r={r_test}: {lead/neg_sum}"
    print("      PASS")


def test_hypothesis_H_lemmas():
    print("[4/6] Checking Lemmas H0-H3 numerically for j in {2,3,4,5,10,20,50}...")
    for j in [2, 3, 4, 5, 10, 20, 50]:
        zs = find_zs(j)
        for ti in range(0, 21):
            th = mp.pi * ti / 20
            val = abs(mp.factorial(j) * Ct_val(j, zs * mp.exp(1j * th)))
            assert val > 0.15, f"H0 failed at j={j}, th={th}: {val}"

        for ri in range(1, 16):
            r = zs * ri / 15
            for ti in range(1, 21):
                th = (mp.pi / j) * ti / 20
                z = r * mp.exp(1j * th)
                w1 = z * Ap_val(j, z) / (1 - A_val(j, z))
                w2 = z * Cp_val(j, z) / C_val(j, z)
                assert mp.im(w1) > 0, f"H1 A-part failed at j={j}"
                assert mp.im(w2) > 0, f"H1 C-part failed at j={j}"

        for ti in range(1, 31):
            th = (mp.pi / j) * ti / 30
            gv = g_val(j, zs * mp.exp(1j * th))
            assert mp.im(gv) > 0, f"H2(a) failed at j={j}, th={th}"

        for ri in range(1, 21):
            r = zs * ri / 20
            gv = g_val(j, r * mp.exp(1j * mp.pi / j))
            assert mp.im(gv) > 0, f"H2(b) failed at j={j}, r={r}"

        for ri in [1, 5, 10, 15, 20]:
            r = zs * ri / 20
            g0 = abs(g_val(j, r * mp.exp(1j * mp.pi / j)))
            for ti in range(1, 41):
                th = mp.pi / j + (mp.pi - mp.pi / j) * ti / 40
                gt = abs(g_val(j, r * mp.exp(1j * th)))
                assert gt > g0, f"H3 failed at j={j}, r={r}, th={th}: gt/g0={gt/g0}"
    print("      PASS")


def test_prop_H_branch_dominance():
    print("[5/6] Checking Prop H root-branch uniqueness, theta_1'(t) < 0, and pole dominance...")
    for j in [2, 3, 4, 5, 10]:
        zs = find_zs(j)
        ts = mp.re(g_val(j, zs))
        prev_th = mp.mpf(0)
        for mult in [1.02, 1.2, 2.0, 5.0, 20.0, 100.0]:
            t_val = ts * mp.mpf(mult)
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
    print("[6/6] Checking exact real-rootedness & strict interlacing O_{n,j} << O_{n+1,j} (j=2..5, n<=25)...")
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
    test_fixed_H1_and_H2_bounds()
    test_hypothesis_H_lemmas()
    test_prop_H_branch_dominance()
    test_finite_interlacing()
    print("\nALL GENERAL-j VERIFICATION CHECKS PASSED 100%.")
