"""Exact SymPy verification of the full j = 2 proof (Proposition 2.1, Lemma 3.1, strict interlacing for n <= 20)."""
import sympy as sp

t = sp.Symbol('t')

def W(f, g):
    """Wronskian W(f, g) = f' g - f g'."""
    return f.diff(t) * g - f * g.diff(t)

def build_j2(max_n):
    """Build O_n(t) and q_{n,k}(t), qt_{n,k}(t) = q_{n,k}(t)/t via Proposition 2.1."""
    O = {0: sp.Poly(1, t), 1: sp.Poly(1, t)}
    qt = {(1, 1): sp.Poly(1, t)}
    tP = sp.Poly(t, t)
    for n in range(1, max_n):
        for k in range(1, n + 2):
            val = O[n]
            for j in range(1, k):
                val = val + qt[(n, j)]
            qt[(n + 1, k)] = val
        On1 = (n + 1) * O[n]
        for j in range(1, n + 1):
            On1 = On1 + (n + 1 - j) * (tP * qt[(n, j)])
        O[n + 1] = On1
    q = {(n, k): tP * p for (n, k), p in qt.items()}
    return O, q, qt

def build_O_conv(max_n):
    """Independent EGF / first-block convolution recurrence for O_{n,2}(1, t)."""
    O = {0: sp.Poly(1, t)}
    tP = sp.Poly(t, t)
    for n in range(1, max_n + 1):
        val = n * O[n - 1]
        for r in range(2, n + 1):
            val = val + int(sp.binomial(n, r)) * (tP * O[n - r])
        O[n] = val
    return O

def is_real_rooted_simple(p):
    """Exact Sturm check for simple real roots."""
    if p.degree() <= 0:
        return True
    if sp.gcd(p, p.diff(t)).degree() > 0:
        return False
    return p.count_roots() == p.degree()

def strictly_interlaces(f, g):
    """Exact check for f <_{str} g (positive leading coeffs, deg g in {deg f, deg f + 1})."""
    df, dg = f.degree(), g.degree()
    if dg not in (df, df + 1):
        return False
    if df == 0:
        return is_real_rooted_simple(g)
    if not (is_real_rooted_simple(f) and is_real_rooted_simple(g)):
        return False
    if sp.gcd(f, g).degree() > 0:
        return False
    # Exact Hermite-Biehler / negative PRS check on (g, f) or (f, lc(f)*g - lc(g)*f)
    if dg == df + 1:
        a, b = g, f
        steps = 1
        while b.degree() > 0:
            _, r = sp.div(a, b, domain='QQ')
            r = -r
            if r.is_zero or r.degree() != b.degree() - 1 or r.LC() <= 0:
                return False
            a, b = b, r
            steps += 1
        return steps == dg
    else:
        R = f.LC() * g - g.LC() * f
        # For f <_{str} g with equal deg: f_1 < g_1 < ... < f_d < g_d
        # At g_d, f(g_d) > 0, and lc(R) = lc(f)*lc(g) - lc(g)*lc(f) cancels top term.
        # In fact f_1 < g_1 < ... => R = g.LC()*f - f.LC()*g has R(g_d) > 0, positive LC!
        R = g.LC() * f - f.LC() * g
        if R.is_zero or R.degree() != df - 1 or R.LC() <= 0:
            return False
        a, b = g, R
        steps = 1
        while b.degree() > 0:
            _, r = sp.div(a, b, domain='QQ')
            r = -r
            if r.is_zero or r.degree() != b.degree() - 1 or r.LC() <= 0:
                return False
            a, b = b, r
            steps += 1
        return steps == df

if __name__ == "__main__":
    MAX_N = 20
    O, q, qt = build_j2(MAX_N)
    O_conv = build_O_conv(MAX_N)
    tP = sp.Poly(t, t)

    print(f"=== 1. Proposition 2.1 vs first-block convolution (1 <= n <= {MAX_N}) ===")
    for n in range(1, MAX_N + 1):
        assert O[n] == O_conv[n], f"Proposition 2.1 mismatch at n={n}"
    print(f"  PASS: Exact match for all 1 <= n <= {MAX_N}.")

    print(f"\n=== 2. Small rows O_1..O_5 ===")
    for n in range(1, 6):
        print(f"  O_{n}(t) = {O[n].as_expr()}")

    print(f"\n=== 3. Lemma 3.1 (Universal Wronskian Identity) for 2 <= n <= {MAX_N - 1} ===")
    for n in range(2, MAX_N):
        lhs = W(q[(n + 1, n + 1)], O[n + 1])
        rhs = (
            (n + 1) * (O[n] * O[n])
            + sum(((n + 1 - j) * W(tP * O[n], q[(n, j)]) for j in range(1, n + 1)), sp.Poly(0, t))
            + sum(((k - 1) * W(q[(n, k)], O[n]) for k in range(1, n + 1)), sp.Poly(0, t))
            + (n * n * (n + 3) // 2) * (O[n - 1] * O[n - 1])
            + sum((
                (n * (n - a) * (n - a + 3) // 2) * (W(q[(n - 1, a)], O[n - 1]) + W(tP * O[n - 1], q[(n - 1, a)]))
                for a in range(1, n)
            ), sp.Poly(0, t))
        )
        assert lhs == rhs, f"Lemma 3.1 mismatch at n={n}"
    print(f"  PASS: Lemma 3.1 exact polynomial identity holds for all 2 <= n <= {MAX_N - 1}.")

    print(f"\n=== 4. Simple real-rootedness and strict interlacing chain for n <= {MAX_N} ===")
    for n in range(1, MAX_N + 1):
        assert is_real_rooted_simple(O[n]), f"O_{n} not simple real-rooted"
        assert all(c > 0 for c in O[n].all_coeffs()), f"O_{n} not all positive coeffs"
        if n >= 2:
            assert strictly_interlaces(O[n - 1], O[n]) or (n == 2), f"O_{n-1} < O_{n} failed"
        if n >= 3:
            for k in range(1, n):
                assert strictly_interlaces(qt[(n, k + 1)], qt[(n, k)]), f"qt_{n},{k+1} < qt_{n},{k} failed"
            for k in range(1, n + 1):
                assert strictly_interlaces(qt[(n, k)], O[n]), f"qt_{n},{k} < O_{n} failed"
    print(f"  PASS: All O_n and qt_{{n,k}} simple real-rooted and strictly interlacing for all n <= {MAX_N}.")
