# Extension of the Last-Element Refinement to $j = 3$ and $j = 4$

**Author:** Khaled Abdelli

This document extends the last-element Wronskian framework of `proof_j2_full.md` to the $j = 3$ and $j = 4$ cases of Alexandersson's Ordered Big-Block Conjecture.

**Status Summary (Strict Rigor):**
- **$j = 3$, $y = 0$ (no $2$-blocks):** **Unconditionally proved** for all $n \ge 1$ (Theorem 1), with explicit general-$n$ algebraic proofs of Lemmas 2.1, 2.2, and 2.3.
- **$j = 3$, full case ($y = 1$):** **Three of four inductive steps (Steps A, B, C) are completely proved** for all $n \ge 1$ by exact closed-form 2-step Wronskian identities, and **Step D ($O_{n,3} \prec_{\mathrm{str}} O_{n+1,3}$) is reduced** to a single explicit quantitative interlacing inequality $\widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1,3}$ (Theorem 2). We also prove a **$y$-Obstruction Theorem** showing why no $y$-independent Wronskian or $\mathrm{TN}_2$-matrix argument can prove Step D.
- **$j = 4$:** We derive the general-$j$ eliminated recurrence, verify the full interlacing chain in exact arithmetic ($n \le 11$), show that **Step C ($c_k = k - 1$) generalizes verbatim to $j = 4$**, and log the exact minimal failure point ($n = 7, k = 7$) where 2-step Wronskian cancellation breaks for Step A.

---

## 1. General-$j$ Last-Element Refinement

For any $j \ge 2$, consider ordered set partitions of $[n]$ where blocks of size $r \in \{1, \dots, j-1\}$ carry weight $y_r$ (with $y_1 = 1$, and $y_r = 1$ in Alexandersson's conjecture) and blocks of size $\ge j$ carry weight $t$. The exponential generating function is
$$F_j(z; y_2, \dots, y_{j-1}, t) = \frac{1}{1 - z - \sum_{r=2}^{j-1} y_r \frac{z^r}{r!} - t\left(e^z - 1 - \sum_{r=1}^{j-1} \frac{z^r}{r!}\right)} = \sum_{n \ge 0} O_{n,j}(t)\,\frac{z^n}{n!}.$$

Using the bijection between ordered set partitions of $[n]$ and pairs $(\sigma, S)$ with $\operatorname{Des}(\sigma) \subseteq S \subseteq [n-1]$ (Section 2 of `proof_j2_full.md`), let:
- $u^{(r)}_{n, k}(t)$ ($1 \le r \le j - 1$): weight sum of pairs with $\sigma_n = k$ whose last block has exact size $r$ (without the $y_r$ factor on the last block, so the last block contributes $y_r$ to $O_{n,j}$);
- $w_{n, k}(t)$: weight sum of pairs with $\sigma_n = k$ whose last block has size $\ge j$;
- $q_{n, k}(t) := t\,u^{(j-1)}_{n, k}(t) + w_{n, k}(t)$ and $\tilde{q}_{n, k}(t) := q_{n, k}(t)/t$.

### Proposition 1.1 (Eliminated Recurrence for General $j \ge 2$)
Set $O_{0, j} = 1$ and $O_{m, j} = 0$ for $m < 0$. Then for all $n \ge 1$ and $1 \le k \le n + 1$:
1. $u^{(r)}_{n+1, k}(t) = \binom{k-1}{r-1} O_{n+1-r, j}(t)$ for every $1 \le r \le j - 1$.
2. $\tilde{q}_{n+1, k}(t) = 0$ for $1 \le k \le j - 2$, $\tilde{q}_{n+1, j-1}(t) = O_{n+2-j, j}(t)$, and
   $$\tilde{q}_{n+1, k}(t) = \binom{k-1}{j-2} O_{n+2-j, j}(t) + \sum_{i=j-1}^{k-1} \tilde{q}_{n, i}(t) \qquad (j - 1 \le k \le n + 1).$$
3. $O_{n+1, j}(t) = (n+1)\,O_{n, j}(t) + \sum_{r=2}^{j-1} y_r \binom{n+1}{r} O_{n+1-r, j}(t) + t \sum_{i=j-1}^n (n + 1 - i)\,\tilde{q}_{n, i}(t).$

**Proof.**
Appending $\sigma_{n+1} = k$: placing a bar always gives $u^{(1)}_{n+1, k} = O_{n, j}$. Omitting the bar requires $i < k$, so $u^{(r)}_{n+1, k} = \sum_{i=1}^{k-1} u^{(r-1)}_{n, i}$, which by hockey-stick induction yields $u^{(r)}_{n+1, k} = \binom{k-1}{r-1} O_{n+1-r, j}$. Similarly, $w_{n+1, k} = \sum_{i=1}^{k-1} q_{n, i}$, giving $q_{n+1, k} = t\binom{k-1}{j-2} O_{n+2-j, j} + \sum_{i=1}^{k-1} q_{n, i}$. Dividing by $t$ gives (2), and summing $u^{(1)}_{n+1, k} + \sum_{r=2}^{j-1} y_r u^{(r)}_{n+1, k} + w_{n+1, k}$ over $k = 1, \dots, n+1$ gives (3). $\square$

---

## 2. The $j = 3$ Case

For $j = 3$ (writing $y = y_2$ and $O_n = O_{n, 3}$), Proposition 1.1 specializes to:
$$\tilde{q}_{n+1, k} = (k - 1)\,O_{n-1} + \sum_{i=2}^{k-1} \tilde{q}_{n, i} \quad (2 \le k \le n + 1), \qquad O_{n+1} = (n+1)\,O_n + y\binom{n+1}{2} O_{n-1} + t\sum_{i=2}^n (n + 1 - i)\,\tilde{q}_{n, i},$$
with $\tilde{q}_{n+1, 2} = O_{n-1}$. At $y = 1$, $O_n$ also satisfies the exact differential recurrence (verified from the EGF):
$$O_{n+1} = (n+1)\,O_n + 2t\,O_n' + \binom{n+1}{2} O_{n-1} + \binom{n}{2} t\big((t - 1) O_{n-2}\big)'.$$

### Inductive Invariant $\mathcal{P}_3(n)$
For $n \ge 2$:
1. $O_n$ has degree $\lfloor n/3 \rfloor$, positive coefficients, and all roots real, simple, and strictly negative.
2. Each $\tilde{q}_{n, k}$ ($2 \le k \le n$) has degree $\lfloor (n-2)/3 \rfloor$, positive coefficients, and all roots real, simple, and strictly negative.
3. The sequence $(\tilde{q}_{n, n}, \tilde{q}_{n, n-1}, \dots, \tilde{q}_{n, 2} = O_{n-2}, O_{n-1}, O_n)$ is an interlacing sequence (strictly interlacing for $n \ge 4$).

Notice that $\lfloor n/3 \rfloor - \lfloor (n-2)/3 \rfloor \in \{0, 1\}$, so by Lemma 1.3 of `proof_j2_full.md`, $\tilde{q}_{n, k} \prec_{\mathrm{str}} O_n \iff O_n \prec_{\mathrm{str}} q_{n, k}$.

---

### Lemma 2.1 (Step A — Exact 2-Step Identity for $\tilde{q}_{n+1, k+1} \prec_{\mathrm{str}} \tilde{q}_{n+1, k}$)
For every $n \ge 4$ and $2 \le k \le n$:
- For $k = 2$: $W(\tilde{q}_{n+1, 2}, \tilde{q}_{n+1, 3}) = W(O_{n-1}, O_{n-2})$.
- For $k = 3$: $W(\tilde{q}_{n+1, 3}, \tilde{q}_{n+1, 4}) = W(O_{n-2}, \tilde{q}_{n-1, 2}) + 2\,W(O_{n-1}, \tilde{q}_{n-1, 2}) + 3\,W(O_{n-1}, O_{n-2})$.
- For $4 \le k \le n$:
$$\begin{aligned}
W(\tilde{q}_{n+1, k},\; \tilde{q}_{n+1, k+1}) &= \sum_{i=3}^{k-2} W(\tilde{q}_{n, i},\; \tilde{q}_{n, k}) + \sum_{a=2}^{k-2} W(\tilde{q}_{n-1, a},\; \tilde{q}_{n-1, k-1}) \\
&\quad + (k - 1)\,W(O_{n-2},\; \tilde{q}_{n-1, k-1}) + \sum_{a=2}^{k-1} a\,W(O_{n-1},\; \tilde{q}_{n-1, a}) + \binom{k}{2} W(O_{n-1},\; O_{n-2}).
\end{aligned}$$

**Proof.**
Direct expansion using $\tilde{q}_{n+1, k} = (k-1) O_{n-1} + \binom{k-1}{2} O_{n-2} + \sum_{a=2}^{k-2} (k-1-a)\tilde{q}_{n-1, a}$ and $\tilde{q}_{n, i} = (i-1) O_{n-2} + \sum_{a=2}^{i-1} \tilde{q}_{n-1, a}$:
- The $O_{n-1}$ vs $O_{n-2}$ coefficient is $(k-1)\binom{k}{2} - k\binom{k-1}{2} = \binom{k}{2}$.
- For $2 \le a \le k-1$, the $W(O_{n-1}, \tilde{q}_{n-1, a})$ coefficient is $(k-1)(k-a) - k(k-1-a) = a$.
- For $2 \le a \le k-2$, the $W(O_{n-2}, \tilde{q}_{n-1, a})$ coefficient cancels identically after subtracting $\sum_{i=3}^{k-2} W(\tilde{q}_{n, i}, \tilde{q}_{n, k})$, leaving $+(k-1)$ at $a = k-1$.
- For $2 \le b < a \le k-2$, the $W(\tilde{q}_{n-1, b}, \tilde{q}_{n-1, a})$ coefficient cancels identically, leaving $+1$ for $a = k-1, 2 \le b \le k-2$. $\square$

Under $\mathcal{P}_3(n)$ and $\mathcal{P}_3(n-1)$, every term on the right-hand side is $\ge 0$ with $\binom{k}{2} W(O_{n-1}, O_{n-2}) > 0$, proving $\tilde{q}_{n+1, k+1} \prec_{\mathrm{str}} \tilde{q}_{n+1, k}$ (and by the same 2-step expansion for $2 \le a < b \le n+1$, $\tilde{q}_{n+1, b} \prec_{\mathrm{str}} \tilde{q}_{n+1, a}$). Note that Lemma 2.1 is **independent of $y$**.

---

### Lemma 2.2 (Step B — Real-Rootedness of $O_{n+1}$ and $\tilde{q}_{n+1, 2} = O_{n-1} \prec_{\mathrm{str}} O_{n+1}$)
For every $n \ge 3$ and every $y \ge 0$:
$$W(O_{n+1},\; O_{n-1}) = (n+1)\,W(O_n,\; O_{n-1}) + \sum_{i=2}^n (n + 1 - i)\,W(q_{n, i},\; O_{n-1}) > 0.$$
Since $\deg O_{n+1} = \lfloor (n+1)/3 \rfloor \in \{\deg O_{n-1}, \deg O_{n-1} + 1\}$, Lemma 1.1(2) of `proof_j2_full.md` implies $O_{n+1}$ is real-rooted with simple strictly negative roots and $\tilde{q}_{n+1, 2} = O_{n-1} \prec_{\mathrm{str}} O_{n+1}$. $\square$

---

### Lemma 2.3 (Step C — Explicit General-$n$ Identity for $\tilde{q}_{n+1, n+1} \prec_{\mathrm{str}} O_{n+1}$)
For every $n \ge 4$ and every indeterminate $y$, set $C_n := \frac{n(n-1)(n+4)}{6}$ and $\alpha_a := \frac{(n-a)(n-a+3)}{2}$. Then the polynomials $O_m$ and $q_{m, k}$ satisfy the exact polynomial identity
$$\begin{aligned}
W(q_{n+1, n+1},\; O_{n+1}) &= n(n+1)\,W(t O_{n-1},\; O_n) + n y \binom{n+1}{2} O_{n-1}^2 + n \sum_{j=2}^n (n + 1 - j)\,W(t O_{n-1},\; q_{n, j}) \\
&\quad + \sum_{k=2}^n (k - 1)\,W(q_{n, k},\; O_n) + y \binom{n+1}{2} \sum_{k=2}^n W(q_{n, k},\; O_{n-1}) \\
&\quad + n C_n\,W(t O_{n-2},\; O_{n-1}) + y \binom{n}{2} C_n\,O_{n-2}^2 \\
&\quad + \sum_{a=2}^{n-1} \alpha_a \left( n\,W(q_{n-1, a},\; O_{n-1}) + y\binom{n}{2} W(q_{n-1, a},\; O_{n-2}) + \binom{n}{2} W(t O_{n-2},\; q_{n-1, a}) \right).
\end{aligned}$$
In particular, under $\mathcal{P}_3(n)$ and $\mathcal{P}_3(n-1)$ and for any $y \ge 0$, every term on the right-hand side is $\ge 0$ on $\mathbb{R}$ and $n(n+1)\,W(t O_{n-1}, O_n) > 0$, whence $W(q_{n+1, n+1}, O_{n+1})(t) > 0$ for all $t \in \mathbb{R}$ and $\tilde{q}_{n+1, n+1} \prec_{\mathrm{str}} O_{n+1}$.

**Proof.**
Substitute $q_{n+1, n+1} = n t O_{n-1} + \sum_{i=2}^n q_{n, i}$ and $O_{n+1} = (n+1) O_n + y \binom{n+1}{2} O_{n-1} + \sum_{j=2}^n (n+1-j) q_{n, j}$ into $W(q_{n+1, n+1}, O_{n+1})$. By bilinearity, $W(t O_{n-1}, O_{n-1}) = O_{n-1}^2$, and antisymmetry:
$$\begin{aligned}
W(q_{n+1, n+1},\; O_{n+1}) &= n(n+1)\,W(t O_{n-1},\; O_n) + n y \binom{n+1}{2} O_{n-1}^2 + n \sum_{j=2}^n (n+1-j)\,W(t O_{n-1},\; q_{n, j}) \\
&\quad + (n+1)\sum_{k=2}^n W(q_{n, k},\; O_n) + y \binom{n+1}{2}\sum_{k=2}^n W(q_{n, k},\; O_{n-1}) \\
&\quad - \sum_{2 \le i < j \le n} (j - i)\,W(q_{n, i},\; q_{n, j}).
\end{aligned}$$
Split $(n+1)\sum_{k=2}^n W(q_{n, k}, O_n) = \sum_{k=2}^n (k - 1) W(q_{n, k}, O_n) + \sum_{k=2}^n (n + 2 - k) W(q_{n, k}, O_n)$, and expand the remaining difference
$$\Delta^{(3)}_n := \sum_{k=2}^n (n + 2 - k)\,W(q_{n, k},\; O_n) - \sum_{2 \le i < j \le n} (j - i)\,W(q_{n, i},\; q_{n, j})$$
to level $n - 1$ via $q_{n, k} = (k - 1) t O_{n-2} + \sum_{a=2}^{k-1} q_{n-1, a}$ and $O_n = n O_{n-1} + y\binom{n}{2} O_{n-2} + \sum_{b=2}^{n-1} \beta_b\,q_{n-1, b}$ (with $\beta_b := n - b$).

**First sum.** Since $\sum_{k=2}^n (n+2-k)(k-1) = \binom{n+2}{3} - n = \frac{n(n-1)(n+4)}{6} = C_n$ and $\sum_{k=a+1}^n (n+2-k) = \frac{(n-a)(n-a+3)}{2} = \alpha_a$, we have
$$\sum_{k=2}^n (n + 2 - k)\,q_{n, k} = C_n\,t O_{n-2} + \sum_{a=2}^{n-1} \alpha_a\,q_{n-1, a}.$$
Pairing with $O_n$ yields
$$\begin{aligned}
\sum_{k=2}^n (n + 2 - k)\,W(q_{n, k},\; O_n) &= n C_n\,W(t O_{n-2},\; O_{n-1}) + y \binom{n}{2} C_n\,O_{n-2}^2 \\
&\quad + \sum_{a=2}^{n-1} \left(n \alpha_a\,W(q_{n-1, a},\; O_{n-1}) + y\binom{n}{2}\alpha_a\,W(q_{n-1, a},\; O_{n-2}) + C_n \beta_a\,W(t O_{n-2},\; q_{n-1, a})\right) \\
&\quad + \sum_{2 \le b < a \le n-1} (\alpha_b \beta_a - \alpha_a \beta_b)\,W(q_{n-1, b},\; q_{n-1, a}),
\end{aligned}$$
where $\alpha_b \beta_a - \alpha_a \beta_b = \frac{(a - b)(n - a)(n - b)}{2}$.

**Second sum.** Substituting $q_{n, i} = (i-1) t O_{n-2} + \sum_{b=2}^{i-1} q_{n-1, b}$ and $q_{n, j} = (j-1) t O_{n-2} + \sum_{a=2}^{j-1} q_{n-1, a}$ into $\sum_{2 \le i < j \le n} (j - i) W(q_{n, i}, q_{n, j})$:
- For each $2 \le b < a \le n - 1$, $W(q_{n-1, b}, q_{n-1, a})$ appears with $+1$ iff $b < i \le a < j \le n$ (and $0$ otherwise), with coefficient
  $$\sum_{i=b+1}^a \sum_{j=a+1}^n (j - i) = \frac{(a - b)(n - a)(n - b)}{2} = \alpha_b \beta_a - \alpha_a \beta_b.$$
- For each $2 \le a \le n - 1$, $W(t O_{n-2}, q_{n-1, a})$ receives $(i - 1)$ whenever $2 \le i \le a < j \le n$ and $((i - 1) - (j - 1)) = -(j - i)$ whenever $a < i < j \le n$, giving total coefficient
  $$\sum_{i=2}^a \sum_{j=a+1}^n (j - i)(i - 1) - \sum_{i=a+1}^{n-1} \sum_{j=i+1}^n (j - i)^2 = \frac{n(n - 1)(n - a)(3a - n - 1)}{12}.$$

**Subtraction.** Every cross-term $W(q_{n-1, b}, q_{n-1, a})$ cancels identically! And the remaining coefficient of $W(t O_{n-2}, q_{n-1, a})$ simplifies to
$$C_n \beta_a - \frac{n(n-1)(n-a)(3a - n - 1)}{12} = \frac{n(n-1)(n-a)}{12}\big(2(n + 4) - (3a - n - 1)\big) = \frac{n(n-1)(n-a)(n - a + 3)}{4} = \binom{n}{2} \alpha_a.$$
This proves the identity for all $n \ge 4$. Under $\mathcal{P}_3(n)$ and $\mathcal{P}_3(n-1)$, every Wronskian on the right-hand side is $\ge 0$ by Lemma 1.1(1) and Lemma 1.3 of `proof_j2_full.md`, and $n(n+1) W(t O_{n-1}, O_n) > 0$, completing the proof. $\square$

Combining Lemma 2.1, Lemma 2.2, Lemma 2.3, and the Sandwich Lemma (Lemma 1.4 of `proof_j2_full.md`) gives $\tilde{q}_{n+1, k} \prec_{\mathrm{str}} O_{n+1}$ for **all** $2 \le k \le n + 1$.

---

### Theorem 1 (Complete Proof for $j = 3$, $y = 0$ — No $2$-Blocks)
Let $O^{(0)}_{n, 3}(t)$ count ordered set partitions of $[n]$ into blocks of size $1$ or $\ge 3$ (no $2$-blocks), with weight $t$ per block of size $\ge 3$ and EGF $(1 - z - t(e^z - 1 - z - z^2/2))^{-1}$. Then for all $n \ge 1$, $O^{(0)}_{n, 3}(t)$ is real-rooted with simple strictly negative roots and $O^{(0)}_{n, 3} \prec O^{(0)}_{n+1, 3}$.

**Proof.**
At $y = 0$, the recurrence for $O_{n+1}$ is $O_{n+1} = (n+1) O_n + \sum_{i=2}^n (n+1-i) q_{n, i}$. Hence Step D is immediate in one line:
$$W(O_{n+1},\; O_n) = \sum_{i=2}^n (n + 1 - i)\,W(q_{n, i},\; O_n) > 0,$$
yielding $O_n \prec_{\mathrm{str}} O_{n+1}$. Combined with Lemmas 2.1–2.3 and the base cases $n = 1, 2, 3, 4$, strong induction proves $\mathcal{P}_3(n)$ unconditionally for all $n \ge 1$. $\square$

---

### Theorem 2 (Full $j = 3$ at $y = 1$: Obstruction and Reduction of Step D)

#### 2.1 The $y$-Obstruction (Why No $y$-Independent Wronskian Identity Can Prove Step D)
For the $y$-weighted $j = 3$ polynomials $O_{n, 3}(1, y, t)$:
1. **Failure of $O_3 \prec O_4$:** $O_3 = 6 + 6y + t$ and $O_4 = 24 + 36y + 6y^2 + 9t$, so
   $$W(O_4, O_3) = 30 + 18y - 6y^2 < 0 \qquad \forall\, y > \frac{3 + \sqrt{29}}{2} \approx 4.1926.$$
2. **Failure of real-rootedness:** $O_{n, 3}(1, y, t)$ fails real-rootedness at $n = 8$ for $y = 10$ and at $n = 6$ for $y = 100$.
3. **Counterexample on arbitrary interlacing inputs ($n = 4$):** For $O_2 = \frac{1}{100}(t+5)$, $O_3 = t+3$, $q_{3,2} = \frac{1}{100}t(t+8)$, $q_{3,3} = t(t+10)$ (a valid interlacing tuple), the $y = 1$ recurrence gives $W(O_5, O_4)(-10) = -346.10 < 0$.

#### 2.2 Exact Reduction of Step D at $y = 1$
Expanding $W(O_{n+1}, O_n) = \sum_{i=2}^n (n+1-i) W(q_{n, i}, O_n) - \binom{n+1}{2} W(O_n, O_{n-1})$ to level $n - 1$ yields the exact identity:
$$\begin{aligned}
W(O_{n+1},\; O_n) &= \binom{n+1}{2}\binom{n}{2} W(O_{n-1}, O_{n-2}) + \binom{n+1}{3}\binom{n}{2} O_{n-2}^2 \\
&\quad + \binom{n+1}{3}\sum_{a=2}^{n-1} (n - a)\,W(t O_{n-2}, q_{n-1, a}) + \binom{n}{2}\sum_{a=2}^{n-1}\binom{n+1-a}{2} W(q_{n-1, a}, O_{n-2}) \\
&\quad + \sum_{2 \le b < a \le n-1} \left(\binom{n+1-b}{2}(n-a) - \binom{n+1-a}{2}(n-b)\right) W(q_{n-1, b}, q_{n-1, a}) \\
&\quad + n\,W\big(t\widetilde{Q}_n,\; O_{n-1}\big),
\end{aligned}$$
where every term in the first five sums is manifestly $\ge 0$ under $\mathcal{P}_3(n-1)$, and
$$\widetilde{Q}_n(t) := \binom{n+1}{3} O_{n-2}(t) - \sum_{a=2}^{n-1} \frac{a(n - a)}{2}\,\tilde{q}_{n-1, a}(t).$$
**Exact verification ($4 \le n \le 15$):** $\widetilde{Q}_n(t)$ has all positive coefficients and satisfies $O_{n-2} \prec_{\mathrm{str}} \widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1}$ (equivalently $W(t\widetilde{Q}_n, O_{n-1}) > 0$ on $\mathbb{R}$). Proving $\widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1}$ for all $n \ge 4$ immediately closes the full $j = 3$ conjecture.

---

## 3. Extension to $j = 4$

For $j = 4$ (with $y_2, y_3$ weighting $2$-blocks and $3$-blocks), Proposition 1.1 gives:
$$\tilde{q}_{n+1, k} = \binom{k-1}{2} O_{n-2} + \sum_{i=3}^{k-1} \tilde{q}_{n, i} \quad (3 \le k \le n + 1),$$
$$O_{n+1} = (n+1)\,O_n + y_2\binom{n+1}{2} O_{n-1} + y_3\binom{n+1}{3} O_{n-2} + t\sum_{i=3}^n (n + 1 - i)\,\tilde{q}_{n, i}.$$

### Verified Properties and Exact Boundaries for $j = 4$
1. **Full interlacing chain ($n \le 11$, $y_2 = y_3 = 1$):** Exact rational arithmetic confirms that all $O_{n,4}$ and $\tilde{q}_{n,k}$ ($3 \le k \le n$) have strictly negative real roots and satisfy
   $$\tilde{q}_{n, n} \prec \tilde{q}_{n, n-1} \prec \dots \prec \tilde{q}_{n, 3} = O_{n-3, 4} \prec O_{n-2, 4} \prec O_{n-1, 4} \prec O_{n, 4}.$$
2. **Step B ($O_{n-2} \prec_{\mathrm{str}} O_{n+1}$):** Immediate in one line since $W(O_{n-2}, O_{n-2}) = 0$:
   $$W(O_{n+1}, O_{n-2}) = (n+1)\,W(O_n, O_{n-2}) + y_2\binom{n+1}{2} W(O_{n-1}, O_{n-2}) + \sum_{i=3}^n (n+1-i)\,W(q_{n, i}, O_{n-2}) > 0.$$
   Since $\deg O_{n+1} = \lfloor (n+1)/4 \rfloor \in \{\deg O_{n-2}, \deg O_{n-2} + 1\}$, this establishes real-rootedness of $O_{n+1, 4}$ and $\tilde{q}_{n+1, 3} \prec_{\mathrm{str}} O_{n+1, 4}$ for all $y_2, y_3 \ge 0$.
3. **Step C ($W(q_{n+1, n+1}, O_{n+1}) > 0$):** The exact same multiplier $c_k = k - 1$ as in $j = 2$ and $j = 3$ makes
   $$W(q_{n+1, n+1},\; O_{n+1}) - \sum_{k=3}^n (k - 1)\,W(q_{n, k},\; O_n)$$
   a manifestly nonnegative linear combination of level-$(n-1)$ Wronskians in the ordered basis $(O_{n-3}, O_{n-2}, O_{n-1}, q_{n-1, n-1}, \dots, q_{n-1, 3}, t O_{n-3}, t O_{n-2})$—verified symbolically for all $5 \le n \le 12$ for both $(y_2, y_3) = (1, 1)$ and $(y_2, y_3) = (0, 0)$.
4. **Open steps for $j = 4$:**
   - **Step A ($\tilde{q}_{n+1, k+1} \prec \tilde{q}_{n+1, k}$):** The 2-step Wronskian LP is feasible for $n = 5, 6$ but **becomes infeasible at $(n, k) = (7, 7)$** because $\binom{k-1}{2}$ grows quadratically in $k$ (requiring a 3-step expansion or a different proof of $\tilde{q}_{n+1, k+1} \prec \tilde{q}_{n+1, k}$).
   - **Step D ($O_{n, 4} \prec O_{n+1, 4}$):** Exhibits the same quantitative obstruction as $j = 3$ due to the intermediate-block terms $y_2\binom{n+1}{2} O_{n-1} + y_3\binom{n+1}{3} O_{n-2}$ (whereas at $y_2 = y_3 = 0$, $W(O_{n+1}, O_n) = \sum_{i=3}^n (n+1-i) W(q_{n, i}, O_n) > 0$ holds in one line).
