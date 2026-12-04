"""Exact SymPy verification of j = 3 (Lemmas 2.1-2.3, y-Obstruction, Q~_n < O_{n-1}) and j = 4 (n <= 11)."""
import sympy as sp
from verify_j2 import is_real_rooted_simple, strictly_interlaces

t, ys = sp.symbols('t y')

def W_poly(f, g):
    return f.diff(t) * g - f * g.diff(t)

def build_j3(max_n, y_val=None):
    """Build j = 3 polynomials O_{n,3} and q_{n,k}, qt_{n,k}. If y_val is None, keep y symbolic."""
    if y_val is None:
        O = {0: sp.Poly(1, t, ys)}
        qt = {}
        tP, yP = sp.Poly(t, t, ys), sp.Poly(ys, t, ys)
        zero = sp.Poly(0, t, ys)
    else:
        O = {0: sp.Poly(1, t)}
        qt = {}
        tP, yP = sp.Poly(t, t), sp.Poly(y_val, t)
        zero = sp.Poly(0, t)
    for m in range(1, max_n + 1):
        for k in range(2, m + 1):
            val = (k - 1) * O.get(m - 2, zero)
            for i in range(2, k):
                val = val + qt[(m - 1, i)]
            qt[(m, k)] = val
        Om = m * O[m - 1]
        if m >= 2:
            Om = Om + int(sp.binomial(m, 2)) * (yP * O[m - 2])
        for i in range(2, m):
            Om = Om + (m - i) * (tP * qt[(m - 1, i)])
        O[m] = Om
    q = {(m, k): tP * p for (m, k), p in qt.items()}
    return O, q, qt

def build_j4(max_n, y2=1, y3=1):
    O = {0: sp.Poly(1, t)}
    qt = {}
    tP = sp.Poly(t, t)
    zero = sp.Poly(0, t)
    for m in range(1, max_n + 1):
        for k in range(3, m + 1):
            val = int(sp.binomial(k - 1, 2)) * O.get(m - 3, zero)
            for i in range(3, k):
                val = val + qt[(m - 1, i)]
            qt[(m, k)] = val
        Om = m * O[m - 1]
        if m >= 2:
            Om = Om + y2 * int(sp.binomial(m, 2)) * O[m - 2]
        if m >= 3:
            Om = Om + y3 * int(sp.binomial(m, 3)) * O[m - 3]
        for i in range(3, m):
            Om = Om + (m - i) * (tP * qt[(m - 1, i)])
        O[m] = Om
    q = {(m, k): tP * p for (m, k), p in qt.items()}
    return O, q, qt

if __name__ == "__main__":
    print("=== 1. j = 3 Lemmas 2.1, 2.2, 2.3 (symbolic arbitrary y, 4 <= n <= 14) ===")
    O_sym, q_sym, qt_sym = build_j3(15, y_val=None)
    tP = sp.Poly(t, t, ys)
    yP = sp.Poly(ys, t, ys)
    zero = sp.Poly(0, t, ys)

    for n in range(4, 15):
        # Lemma 2.1 (Step A)
        for k in range(2, n + 1):
            lhs = W_poly(qt_sym[(n + 1, k)], qt_sym[(n + 1, k + 1)])
            if k == 2:
                rhs = W_poly(O_sym[n - 1], O_sym[n - 2])
            elif k == 3:
                rhs = (W_poly(O_sym[n - 2], qt_sym[(n - 1, 2)])
                       + 2 * W_poly(O_sym[n - 1], qt_sym[(n - 1, 2)])
                       + 3 * W_poly(O_sym[n - 1], O_sym[n - 2]))
            else:
                rhs = (
                    sum((W_poly(qt_sym[(n, i)], qt_sym[(n, k)]) for i in range(3, k - 1)), zero)
                    + sum((W_poly(qt_sym[(n - 1, a)], qt_sym[(n - 1, k - 1)]) for a in range(2, k - 1)), zero)
                    + (k - 1) * W_poly(O_sym[n - 2], qt_sym[(n - 1, k - 1)])
                    + sum((a * W_poly(O_sym[n - 1], qt_sym[(n - 1, a)]) for a in range(2, k)), zero)
                    + int(sp.binomial(k, 2)) * W_poly(O_sym[n - 1], O_sym[n - 2])
                )
            assert lhs == rhs, f"Lemma 2.1 mismatch at n={n}, k={k}"

        # Lemma 2.2 (Step B)
        lhs_B = W_poly(O_sym[n + 1], O_sym[n - 1])
        rhs_B = ((n + 1) * W_poly(O_sym[n], O_sym[n - 1])
                 + sum(((n + 1 - i) * W_poly(q_sym[(n, i)], O_sym[n - 1]) for i in range(2, n + 1)), zero))
        assert lhs_B == rhs_B, f"Lemma 2.2 mismatch at n={n}"

        # Lemma 2.3 (Step C — explicit general-n closed-form identity!)
        Cn = n * (n - 1) * (n + 4) // 6
        lhs_C = W_poly(q_sym[(n + 1, n + 1)], O_sym[n + 1])
        rhs_C = (
            n * (n + 1) * W_poly(tP * O_sym[n - 1], O_sym[n])
            + n * int(sp.binomial(n + 1, 2)) * yP * (O_sym[n - 1] * O_sym[n - 1])
            + n * sum(((n + 1 - j) * W_poly(tP * O_sym[n - 1], q_sym[(n, j)]) for j in range(2, n + 1)), zero)
            + sum(((k - 1) * W_poly(q_sym[(n, k)], O_sym[n]) for k in range(2, n + 1)), zero)
            + int(sp.binomial(n + 1, 2)) * yP * sum((W_poly(q_sym[(n, k)], O_sym[n - 1]) for k in range(2, n + 1)), zero)
            + n * Cn * W_poly(tP * O_sym[n - 2], O_sym[n - 1])
            + int(sp.binomial(n, 2)) * Cn * yP * (O_sym[n - 2] * O_sym[n - 2])
            + sum((
                ((n - a) * (n - a + 3) // 2) * (
                    n * W_poly(q_sym[(n - 1, a)], O_sym[n - 1])
                    + int(sp.binomial(n, 2)) * yP * W_poly(q_sym[(n - 1, a)], O_sym[n - 2])
                    + int(sp.binomial(n, 2)) * W_poly(tP * O_sym[n - 2], q_sym[(n - 1, a)])
                )
                for a in range(2, n)
            ), zero)
        )
        assert lhs_C == rhs_C, f"Lemma 2.3 mismatch at n={n}"
    print("  PASS: Lemmas 2.1, 2.2, and explicit general-n Lemma 2.3 verified symbolically for all 4 <= n <= 14.")

    print("\n=== 2. j = 3 y-Obstruction counterexamples ===")
    O3_y = sp.Poly(6 + 6 * ys + t, t)
    O4_y = sp.Poly(24 + 36 * ys + 6 * ys**2 + 9 * t, t)
    W43 = sp.expand(sp.diff(O4_y.as_expr(), t) * O3_y.as_expr() - O4_y.as_expr() * sp.diff(O3_y.as_expr(), t))
    assert W43 == 30 + 18 * ys - 6 * ys**2
    O_y10, _, _ = build_j3(8, y_val=10)
    O_y100, _, _ = build_j3(6, y_val=100)
    assert not is_real_rooted_simple(O_y10[8]), "Expected O_{8,3}(y=10) to fail real-rootedness"
    assert not is_real_rooted_simple(O_y100[6]), "Expected O_{6,3}(y=100) to fail real-rootedness"
    # Arbitrary interlacing tuple counterexample at n=4, y=1
    O2_c = sp.Rational(1, 100) * (t + 5)
    O3_c = t + 3
    q32_c = sp.Rational(1, 100) * t * (t + 8)
    q33_c = t * (t + 10)
    O4_c = 4 * O3_c + 6 * O2_c + 2 * q32_c + q33_c
    q42_c = 1 * t * O2_c
    q43_c = 2 * t * O2_c + q32_c
    q44_c = 3 * t * O2_c + q32_c + q33_c
    O5_c = 5 * O4_c + 10 * O3_c + 3 * q42_c + 2 * q43_c + q44_c
    W54_val = (sp.diff(O5_c, t) * O4_c - O5_c * sp.diff(O4_c, t)).subs(t, -10)
    assert W54_val < 0, f"Expected W54(-10) < 0, got {W54_val}"
    print(f"  PASS: W(O_4, O_3) = {W43}; O_{{8,3}}(y=10) & O_{{6,3}}(y=100) not real-rooted; tuple W54(-10) = {float(W54_val):.2f} < 0.")

    print("\n=== 3. j = 3 (y = 1) reduction: Q~_n <_{str} O_{n-1,3} for 4 <= n <= 15 ===")
    O3_1, _, qt3_1 = build_j3(15, y_val=1)
    for n in range(4, 16):
        Qtilde = int(sp.binomial(n + 1, 3)) * O3_1[n - 2]
        for a in range(2, n):
            Qtilde = Qtilde - (a * (n - a) // 2) * qt3_1[(n - 1, a)]
        assert all(c > 0 for c in Qtilde.all_coeffs()), f"Qtilde_{n} has non-positive coeff"
        if O3_1[n - 1].degree() >= 1:
            assert strictly_interlaces(Qtilde, O3_1[n - 1]), f"Qtilde_{n} < O_{n-1} failed"
        if O3_1[n - 2].degree() >= 1:
            assert strictly_interlaces(O3_1[n - 2], Qtilde), f"O_{n-2} < Qtilde_{n} failed"
    print("  PASS: Q~_n has all positive coeffs and O_{n-2,3} <_{str} Q~_n <_{str} O_{n-1,3} for all 4 <= n <= 15.")

    print("\n=== 4. j = 4 full interlacing chain for n <= 11 (y_2 = y_3 = 1) ===")
    O4, _, qt4 = build_j4(11, y2=1, y3=1)
    for n in range(1, 12):
        assert is_real_rooted_simple(O4[n]), f"O_{n,4} not simple real-rooted"
        if n >= 5:
            for k in range(3, n):
                assert strictly_interlaces(qt4[(n, k + 1)], qt4[(n, k)]) or qt4[(n, k)].degree() == 0
            for k in range(3, n + 1):
                assert strictly_interlaces(qt4[(n, k)], O4[n])
        if n >= 4:
            assert strictly_interlaces(O4[n - 1], O4[n]) or O4[n - 1].degree() == 0
    print("  PASS: j = 4 full interlacing chain verified exactly for all n <= 11.")
