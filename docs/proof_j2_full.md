# Proof of the Full $j = 2$ Case of Alexandersson's Ordered Big-Block Conjecture

**Author:** Khaled Abdelli

## Theorem
For every $n \ge 1$, let $O_n(t) := O_{n,2}(1, t)$ be the generating polynomial of ordered set partitions of $[n]$ where each block of size at least $2$ carries weight $t$, with exponential generating function
$$F(z, t) = \sum_{n \ge 0} O_n(t)\,\frac{z^n}{n!} = \frac{1}{1 - z - t(e^z - 1 - z)}.$$
Then for every $n \ge 1$:
1. $O_n(t)$ has degree $\lfloor n/2 \rfloor$, positive coefficients, and all roots real, simple, and strictly negative.
2. $O_n(t) \prec O_{n+1}(t)$ (strict Obreschkoff interlacing for all $n \ge 2$).

---

## 1. Preliminaries on Interlacing and Wronskians

Let $f, g \in \mathbb{R}[t]$ be nonzero polynomials with positive leading coefficients and all roots real. Write the roots of $f$ in non-decreasing order (counted with multiplicity) as $\alpha_1 \le \dots \le \alpha_d$ and those of $g$ as $\beta_1 \le \dots \le \beta_e$.

We say **$f$ strictly interlaces $g$**, written $f \prec_{\mathrm{str}} g$, if either:
- $e = d$ and $\alpha_1 < \beta_1 < \alpha_2 < \beta_2 < \dots < \alpha_d < \beta_d$, or
- $e = d + 1$ and $\beta_1 < \alpha_1 < \beta_2 < \dots < \alpha_d < \beta_{d+1}$.

We write $f \prec g$ when the same alternating inequalities hold weakly ($\le$). For any $f, g \in \mathbb{R}[t]$, define the **Wronskian**
$$W(g, f)(t) := g'(t) f(t) - g(t) f'(t).$$
Note that $W$ is bilinear, antisymmetric ($W(f, g) = -W(g, f)$), satisfies $W(f, f) = 0$, $W(t f, f) = f^2$, and $W(t g, t f) = t^2 W(g, f)$.

### Lemma 1.1 (Wronskian Characterization of Strict Interlacing)
Let $f, g \in \mathbb{R}[t]$ have positive leading coefficients with $\deg f = d$ and $\deg g = e \in \{d, d+1\}$.
1. *(Necessity)* If $f \prec_{\mathrm{str}} g$, then $W(g, f)(t) > 0$ for all $t \in \mathbb{R}$. If $f \prec g$, then $W(g, f)(t) \ge 0$ for all $t \in \mathbb{R}$.
2. *(Sufficiency)* If $f$ is real-rooted with simple roots and $W(g, f)(\alpha) > 0$ at every root $\alpha$ of $f$ (in particular, if $W(g, f)(t) > 0$ for all $t \in \mathbb{R}$), then $g$ is real-rooted with simple roots and $f \prec_{\mathrm{str}} g$.

**Proof.**
1. Suppose $f \prec_{\mathrm{str}} g$. Since $f$ has simple roots $\alpha_1 < \dots < \alpha_d$ and positive leading coefficient, $\operatorname{sgn} f'(\alpha_k) = (-1)^{d-k}$. Because $f \prec_{\mathrm{str}} g$ and $g$ has positive leading coefficient, $\operatorname{sgn} g(\alpha_k) = (-1)^{d-k+1}$ for each $k = 1, \dots, d$. Hence $r_k := g(\alpha_k)/f'(\alpha_k) < 0$. By partial fractions,
   $$\frac{g(t)}{f(t)} = c t + c_0 + \sum_{k=1}^d \frac{r_k}{t - \alpha_k},$$
   where $c = 0$ if $e = d$ and $c = \operatorname{lc}(g)/\operatorname{lc}(f) > 0$ if $e = d+1$. Differentiating gives
   $$\frac{W(g, f)(t)}{f(t)^2} = c + \sum_{k=1}^d \frac{-r_k}{(t - \alpha_k)^2} > 0 \qquad (t \notin \{\alpha_1, \dots, \alpha_d\}).$$
   At each root $\alpha_k$, $W(g, f)(\alpha_k) = -g(\alpha_k) f'(\alpha_k) > 0$. Thus $W(g, f)(t) > 0$ for all $t \in \mathbb{R}$. For weak interlacing $f \prec g$, factoring out $h = \gcd(f, g)$ writes $f = h\tilde{f}, g = h\tilde{g}$ with $\tilde{f} \prec_{\mathrm{str}} \tilde{g}$, whence $W(g, f) = h^2 W(\tilde{g}, \tilde{f}) \ge 0$.
2. Suppose $f$ has simple roots $\alpha_1 < \dots < \alpha_d$ and $W(g, f)(\alpha_k) = -g(\alpha_k) f'(\alpha_k) > 0$ for all $k = 1, \dots, d$. Since $\operatorname{sgn} f'(\alpha_k) = (-1)^{d-k}$, we obtain $\operatorname{sgn} g(\alpha_k) = (-1)^{d-k+1}$. By the Intermediate Value Theorem:
   - $g$ has at least one root in each open interval $(\alpha_k, \alpha_{k+1})$ for $k = 1, \dots, d-1$;
   - since $g(\alpha_d) < 0$ and $\lim_{t\to+\infty} g(t) = +\infty$, $g$ has at least one root in $(\alpha_d, +\infty)$;
   - if $e = d + 1$, then $\operatorname{sgn} g(\alpha_1) = (-1)^d$ while $\lim_{t\to-\infty} \operatorname{sgn} g(t) = (-1)^{d+1}$, so $g$ has at least one root in $(-\infty, \alpha_1)$.
   This accounts for all $e$ roots of $g$, all distinct and strictly alternating with those of $f$; hence $f \prec_{\mathrm{str}} g$. $\square$

### Lemma 1.2 (Cone Lemmas)
Let $f, g_1, g_2 \in \mathbb{R}[t]$ have positive leading coefficients.
1. *(Right cone)* If $f \prec_{\mathrm{str}} g_1$ and $f \prec g_2$, and $\deg(g_1 + g_2) \in \{\deg f, \deg f + 1\}$, then $g_1 + g_2$ is real-rooted with simple roots and $f \prec_{\mathrm{str}} g_1 + g_2$.
2. *(Left cone)* If $f_1 \prec_{\mathrm{str}} g$ and $f_2 \prec g$, and $\deg g \in \{\deg(f_1 + f_2), \deg(f_1 + f_2) + 1\}$, then $f_1 + f_2$ is real-rooted with simple roots and $f_1 + f_2 \prec_{\mathrm{str}} g$.
3. *(Sum of an interlacing pair)* If $f \prec_{\mathrm{str}} g$, then $f + g$ is real-rooted with simple roots and $f \prec_{\mathrm{str}} f + g \prec_{\mathrm{str}} g$.

**Proof.**
1. By Lemma 1.1(1), $W(g_1, f) > 0$ and $W(g_2, f) \ge 0$ on $\mathbb{R}$, so $W(g_1 + g_2, f) = W(g_1, f) + W(g_2, f) > 0$ on $\mathbb{R}$. Lemma 1.1(2) yields $f \prec_{\mathrm{str}} g_1 + g_2$.
2. Let $\beta_1 < \dots < \beta_e$ be the simple roots of $g$. By Lemma 1.1(1), $W(g, f_1 + f_2)(\beta_k) = g'(\beta_k)(f_1(\beta_k) + f_2(\beta_k)) > 0$, so $\operatorname{sgn}(f_1 + f_2)(\beta_k) = (-1)^{e-k}$. By IVT, $f_1 + f_2$ has a root in each $(\beta_k, \beta_{k+1})$ ($1 \le k \le e-1$), and if $\deg(f_1 + f_2) = e$, an additional root in $(-\infty, \beta_1)$ since $\operatorname{sgn}(f_1 + f_2)(\beta_1) = (-1)^{e-1}$ while $\lim_{t\to-\infty}\operatorname{sgn}(f_1 + f_2)(t) = (-1)^e$. Thus $f_1 + f_2 \prec_{\mathrm{str}} g$.
3. Immediate from (1) with $(g_1, g_2) = (g, f)$ (since $W(f, f) = 0$) and (2) with $(f_1, f_2) = (f, g)$ (since $W(g, g) = 0$). $\square$

### Lemma 1.3 (Shift / Multiplication by $t$)
Let $f, g \in \mathbb{R}[t]$ have positive leading coefficients and all roots real and strictly negative, with $\deg g \in \{\deg f, \deg f + 1\}$. Then
$$f \prec_{\mathrm{str}} g \iff g \prec_{\mathrm{str}} t f.$$

**Proof.**
Write the roots of $f$ as $\alpha_1 < \dots < \alpha_d < 0$ and the roots of $g$ as $\beta_1 < \dots < \beta_e < 0$. The roots of $t f$ are $\alpha_1 < \dots < \alpha_d < 0$ (degree $d + 1$).
- If $e = d$: $f \prec_{\mathrm{str}} g \iff \alpha_1 < \beta_1 < \dots < \alpha_d < \beta_d < 0 \iff g \prec_{\mathrm{str}} t f$ (since $\deg(t f) = d + 1 = e + 1$).
- If $e = d + 1$: $f \prec_{\mathrm{str}} g \iff \beta_1 < \alpha_1 < \dots < \alpha_d < \beta_{d+1} < 0 \iff g \prec_{\mathrm{str}} t f$ (since $\deg(t f) = d + 1 = e$). $\square$

### Lemma 1.4 (Sandwich Lemma)
Let $f_1, f_2, f_3, g \in \mathbb{R}[t]$ be real-rooted with positive leading coefficients such that $\deg f_1 = \deg f_2 = \deg f_3 = d$ and $\deg g \in \{d, d+1\}$. If $f_1 \prec f_2 \prec f_3$, $f_1 \prec_{\mathrm{str}} g$, and $f_3 \prec_{\mathrm{str}} g$, then $f_2 \prec_{\mathrm{str}} g$.

**Proof.**
Since $\deg f_1 = \deg f_2 = \deg f_3 = d$, $f_1 \prec f_2 \prec f_3$ gives $r_i(f_1) \le r_i(f_2) \le r_i(f_3)$ for every $1 \le i \le d$.
- If $\deg g = d$: for each $1 \le i \le d$, $r_i(f_3) < r_i(g)$ (from $f_3 \prec_{\mathrm{str}} g$) and, for $i \ge 2$, $r_{i-1}(g) < r_i(f_1)$ (from $f_1 \prec_{\mathrm{str}} g$). Hence $r_{i-1}(g) < r_i(f_1) \le r_i(f_2) \le r_i(f_3) < r_i(g)$, so $f_2 \prec_{\mathrm{str}} g$.
- If $\deg g = d + 1$: for each $1 \le i \le d$, $r_i(g) < r_i(f_1)$ (from $f_1 \prec_{\mathrm{str}} g$) and $r_i(f_3) < r_{i+1}(g)$ (from $f_3 \prec_{\mathrm{str}} g$). Hence $r_i(g) < r_i(f_1) \le r_i(f_2) \le r_i(f_3) < r_{i+1}(g)$, so $f_2 \prec_{\mathrm{str}} g$. $\square$

---

## 2. Combinatorial Refinement by Last Element

Write each block of an ordered set partition $\pi = (B_1, \dots, B_m)$ of $[n]$ in increasing order and concatenate the blocks. This yields a bijection between ordered set partitions of $[n]$ and pairs $(\sigma, S)$ where $\sigma \in S_n$ is a permutation and $S \subseteq [n-1]$ (the set of bar positions separating blocks) satisfies $\operatorname{Des}(\sigma) \subseteq S$: every descent must carry a bar, whereas ascents may or may not carry a bar. A block of size $\ge 2$ corresponds to a maximal contiguous bar-free run of length $\ge 2$, and contributes a factor of $t$.

For $n \ge 1$ and $1 \le k \le n$, define:
- $u_{n, k}(t)$: the weight sum of pairs $(\sigma, S)$ on $[n]$ with $\sigma_n = k$ whose last block is a singleton ($n-1 \in S$, or $n = 1$).
- $w_{n, k}(t)$: the weight sum of pairs $(\sigma, S)$ on $[n]$ with $\sigma_n = k$ whose last block has size $\ge 2$ ($n \ge 2$ and $n-1 \notin S$).
- $p_{n, k}(t) := u_{n, k}(t) + w_{n, k}(t)$ (all ordered set partitions of $[n]$ with last element $k$).
- $q_{n, k}(t) := t\,u_{n, k}(t) + w_{n, k}(t)$ (same, except the last block always receives weight $t$).

### Proposition 2.1 (Exact Recurrence)
For $n = 1$, $O_1(t) = 1$ and $q_{1, 1}(t) = t$. For all $n \ge 1$ and $1 \le k \le n + 1$:
$$q_{n+1, k}(t) = t\,O_n(t) + \sum_{j=1}^{k-1} q_{n, j}(t), \qquad O_{n+1}(t) = (n+1)\,O_n(t) + \sum_{j=1}^n (n + 1 - j)\,q_{n, j}(t).$$
Writing $\tilde{q}_{n, k}(t) := q_{n, k}(t)/t$, we have $\tilde{q}_{1, 1}(t) = 1$ and for all $n \ge 1$, $1 \le k \le n + 1$:
$$\tilde{q}_{n+1, k}(t) = O_n(t) + \sum_{j=1}^{k-1} \tilde{q}_{n, j}(t), \qquad O_{n+1}(t) = (n+1)\,O_n(t) + t\sum_{j=1}^n (n + 1 - j)\,\tilde{q}_{n, j}(t).$$

**Proof.**
Given a pair $(\sigma, S)$ on $[n+1]$ with $\sigma_{n+1} = k$, deleting $\sigma_{n+1}$ and order-standardizing the prefix $(\sigma_1, \dots, \sigma_n)$ produces a pair $(\sigma', S')$ on $[n]$ with some last letter $j = \sigma'_n \in \{1, \dots, n\}$. Conversely, appending $k$ to $(\sigma', S')$ (shifting entries $\ge k$ up by $1$) creates an ascent at position $n$ iff $j < k$, and a descent iff $j \ge k$.
- Placing a bar before $k$ is always permitted (for every $j \in \{1, \dots, n\}$) and creates a new singleton block $\{k\}$ of weight $1$, so
  $$u_{n+1, k}(t) = \sum_{j=1}^n \big(u_{n, j}(t) + w_{n, j}(t)\big) = O_n(t).$$
- Omitting the bar before $k$ is permitted iff $j < k$. Appending $k$ to a previous singleton block turns it into a big block (multiplying weight by $t$), whereas appending $k$ to an existing big block leaves its weight unchanged:
  $$w_{n+1, k}(t) = \sum_{j=1}^{k-1} \big(t\,u_{n, j}(t) + w_{n, j}(t)\big) = \sum_{j=1}^{k-1} q_{n, j}(t).$$
Hence $p_{n+1, k}(t) = O_n(t) + \sum_{j=1}^{k-1} q_{n, j}(t)$ and $q_{n+1, k}(t) = t\,O_n(t) + \sum_{j=1}^{k-1} q_{n, j}(t)$. Summing $p_{n+1, k}(t)$ over $k = 1, \dots, n+1$ gives
$$O_{n+1}(t) = \sum_{k=1}^{n+1} p_{n+1, k}(t) = (n+1)\,O_n(t) + \sum_{j=1}^n (n + 1 - j)\,q_{n, j}(t).$$
Since $t \mid q_{1, 1}(t)$, induction shows $t \mid q_{n, k}(t)$ for all $n, k$, yielding the recurrence for $\tilde{q}_{n, k}(t) = q_{n, k}(t)/t$. $\square$

---

## 3. The Universal Wronskian Identity

### Lemma 3.1 (Exact Wronskian Identity)
For every $n \ge 2$, the polynomials $O_n$ and $q_{n, k}$ satisfy the exact polynomial identity
$$\begin{aligned}
W(q_{n+1, n+1},\; O_{n+1}) &= (n+1)\,O_n^2 + \sum_{j=1}^n (n + 1 - j)\,W(t O_n,\; q_{n, j}) \\
&\quad + \sum_{k=1}^n (k - 1)\,W(q_{n, k},\; O_n) + \frac{n^2(n + 3)}{2}\,O_{n-1}^2 \\
&\quad + \sum_{a=1}^{n-1} \frac{n(n - a)(n - a + 3)}{2}\Big(W(q_{n-1, a},\; O_{n-1}) + W(t O_{n-1},\; q_{n-1, a})\Big).
\end{aligned}$$

**Proof.**
Substitute $q_{n+1, n+1} = t O_n + \sum_{i=1}^n q_{n, i}$ and $O_{n+1} = (n+1) O_n + \sum_{j=1}^n (n + 1 - j) q_{n, j}$ into $W(q_{n+1, n+1}, O_{n+1})$. By bilinearity, $W(t O_n, O_n) = O_n^2$, and antisymmetry ($W(q_{n, i}, q_{n, j}) = -W(q_{n, j}, q_{n, i})$):
$$\begin{aligned}
W(q_{n+1, n+1},\; O_{n+1}) &= (n+1)\,O_n^2 + (n+1)\sum_{k=1}^n W(q_{n, k}, O_n) \\
&\quad + \sum_{j=1}^n (n + 1 - j)\,W(t O_n, q_{n, j}) - \sum_{1 \le i < j \le n} (j - i)\,W(q_{n, i}, q_{n, j}).
\end{aligned}$$
Split $(n+1)\sum_{k=1}^n W(q_{n, k}, O_n) = \sum_{k=1}^n (k - 1) W(q_{n, k}, O_n) + \sum_{k=1}^n (n + 2 - k) W(q_{n, k}, O_n)$. It remains to expand the difference
$$\Delta_n := \sum_{k=1}^n (n + 2 - k)\,W(q_{n, k}, O_n) - \sum_{1 \le i < j \le n} (j - i)\,W(q_{n, i}, q_{n, j})$$
in terms of the level-$(n-1)$ polynomials $O_{n-1}$ and $q_{n-1, 1}, \dots, q_{n-1, n-1}$.

**First sum.** Using $q_{n, k} = t O_{n-1} + \sum_{a=1}^{k-1} q_{n-1, a}$, we compute
$$\sum_{k=1}^n (n + 2 - k)\,q_{n, k} = \frac{n(n+3)}{2}\,t O_{n-1} + \sum_{a=1}^{n-1} \alpha_a\,q_{n-1, a}, \qquad \alpha_a := \sum_{k=a+1}^n (n + 2 - k) = \frac{(n - a)(n - a + 3)}{2}.$$
Pairing this with $O_n = n O_{n-1} + \sum_{b=1}^{n-1} \beta_b\,q_{n-1, b}$ (where $\beta_b := n - b$) yields:
$$\begin{aligned}
\sum_{k=1}^n (n + 2 - k)\,W(q_{n, k}, O_n) &= \frac{n^2(n+3)}{2}\,O_{n-1}^2 + \sum_{a=1}^{n-1} n\alpha_a\,W(q_{n-1, a}, O_{n-1}) \\
&\quad + \sum_{a=1}^{n-1} \frac{n(n+3)}{2}\beta_a\,W(t O_{n-1}, q_{n-1, a}) + \sum_{1 \le b < a \le n-1} (\alpha_b \beta_a - \alpha_a \beta_b)\,W(q_{n-1, b}, q_{n-1, a}).
\end{aligned}$$
Here the cross-coefficient simplifies to
$$\alpha_b \beta_a - \alpha_a \beta_b = \frac{(n-a)(n-b)}{2}\big((n - b + 3) - (n - a + 3)\big) = \frac{(a - b)(n - a)(n - b)}{2}.$$

**Second sum.** Substituting $q_{n, i} = t O_{n-1} + \sum_{b=1}^{i-1} q_{n-1, b}$ and $q_{n, j} = t O_{n-1} + \sum_{a=1}^{j-1} q_{n-1, a}$ into $\sum_{1 \le i < j \le n} (j - i) W(q_{n, i}, q_{n, j})$:
- For each $1 \le a \le n-1$, the term $W(t O_{n-1}, q_{n-1, a})$ appears with $+1$ iff $i \le a < j$ (and $0$ otherwise), giving coefficient
  $$\sum_{i=1}^a \sum_{j=a+1}^n (j - i) = a\frac{(n-a)(n+a+1)}{2} - (n-a)\frac{a(a+1)}{2} = \frac{a n (n - a)}{2}.$$
- For each $1 \le b < a \le n-1$, the term $W(q_{n-1, b}, q_{n-1, a})$ appears with $+1$ iff $b < i \le a < j$ (for $a < i < j$ the $+1$ and $-1$ contributions cancel), giving coefficient
  $$\sum_{i=b+1}^a \sum_{j=a+1}^n (j - i) = (a-b)\frac{(n-a)(n+a+1)}{2} - (n-a)\frac{(a-b)(a+b+1)}{2} = \frac{(a - b)(n - a)(n - b)}{2}.$$

**Subtraction.** Every $W(q_{n-1, b}, q_{n-1, a})$ term cancels identically! Moreover, the coefficient of $W(t O_{n-1}, q_{n-1, a})$ simplifies to
$$\frac{n(n+3)(n-a)}{2} - \frac{a n (n - a)}{2} = \frac{n(n - a)(n - a + 3)}{2} = n \alpha_a.$$
This yields the claimed identity. $\square$

---

## 4. Main Inductive Proof

We prove by strong induction on $n \ge 1$ the following statement $\mathcal{P}(n)$:
1. $O_n(t)$ has degree $\lfloor n/2 \rfloor$, positive coefficients, and all roots real, simple, and strictly negative.
2. For each $1 \le k \le n$, $\tilde{q}_{n, k}(t)$ has degree $\lfloor (n-1)/2 \rfloor$, positive coefficients, and all roots real, simple, and strictly negative.
3. For all $1 \le i < j \le n$, $\tilde{q}_{n, j} \prec \tilde{q}_{n, i}$ (strictly for $n \ge 3$), and for all $1 \le k \le n$, $\tilde{q}_{n, k} \prec O_n$ (strictly for $n \ge 2$).

Note that by Lemma 1.3, $\tilde{q}_{n, k} \prec_{\mathrm{str}} O_n$ is equivalent to $O_n \prec_{\mathrm{str}} t\tilde{q}_{n, k} = q_{n, k}$. Furthermore, since $\tilde{q}_{n+1, 1} = O_n$, $\mathcal{P}(n+1)$ directly gives $O_n = \tilde{q}_{n+1, 1} \prec_{\mathrm{str}} O_{n+1}$ for all $n \ge 2$ (and $O_1 = 1 \prec O_2 = 2 + t$).

### Base Cases ($n = 1, 2, 3$)
- **$n = 1$:** $O_1(t) = 1$, $\tilde{q}_{1, 1}(t) = 1$ (both degree $0$, positive). All interlacing conditions hold vacuously.
- **$n = 2$:** $O_2(t) = 2 + t$ (degree $1$, root $-2 < 0$), $\tilde{q}_{2, 1}(t) = 1$, $\tilde{q}_{2, 2}(t) = 2$ (degree $0$, positive). Clearly $\tilde{q}_{2, 2} \prec \tilde{q}_{2, 1}$ and $\tilde{q}_{2, k} \prec_{\mathrm{str}} O_2$.
- **$n = 3$:**
  $$\tilde{q}_{3, 3}(t) = t + 5, \quad \tilde{q}_{3, 2}(t) = t + 3, \quad \tilde{q}_{3, 1}(t) = t + 2, \quad O_3(t) = 7t + 6.$$
  Their roots are $-5 < -3 < -2 < -6/7 < 0$, all strictly negative, simple, and strictly interlacing:
  $$\tilde{q}_{3, 3} \prec_{\mathrm{str}} \tilde{q}_{3, 2} \prec_{\mathrm{str}} \tilde{q}_{3, 1} \prec_{\mathrm{str}} O_3.$$

### Inductive Step ($n \ge 3$: Assume $\mathcal{P}(1), \dots, \mathcal{P}(n)$, Prove $\mathcal{P}(n+1)$)

**Step 1 (Degrees and positive coefficients).**
By Proposition 2.1, $\tilde{q}_{n+1, k} = O_n + \sum_{j=1}^{k-1} \tilde{q}_{n, j}$ has positive coefficients and degree $\max(\lfloor n/2 \rfloor, \lfloor (n-1)/2 \rfloor) = \lfloor n/2 \rfloor$. Likewise, $O_{n+1} = (n+1) O_n + t \sum_{j=1}^n (n+1-j)\tilde{q}_{n, j}$ has positive coefficients and degree $\max(\lfloor n/2 \rfloor, 1 + \lfloor (n-1)/2 \rfloor) = \lfloor (n+1)/2 \rfloor$. In particular, any real root of $\tilde{q}_{n+1, k}$ or $O_{n+1}$ is strictly negative.

**Step 2 (Real-rootedness and pairwise strict interlacing of $\tilde{q}_{n+1, n+1}, \dots, \tilde{q}_{n+1, 1}$).**
We first show by inner induction on $k \in \{1, \dots, n+1\}$ that $\tilde{q}_{n+1, k}$ is real-rooted with simple negative roots and satisfies $\tilde{q}_{n, m} \prec_{\mathrm{str}} \tilde{q}_{n+1, k}$ for all $m \in \{k, \dots, n\}$:
- For $k = 1$: $\tilde{q}_{n+1, 1} = O_n$, which is real-rooted with simple negative roots and satisfies $\tilde{q}_{n, m} \prec_{\mathrm{str}} O_n$ for all $1 \le m \le n$ by $\mathcal{P}(n)$.
- For $k \to k + 1$ ($1 \le k \le n$): we have $\tilde{q}_{n+1, k+1} = \tilde{q}_{n+1, k} + \tilde{q}_{n, k}$, where $\tilde{q}_{n, k} \prec_{\mathrm{str}} \tilde{q}_{n+1, k}$ by the inner induction hypothesis. By Lemma 1.2(3), $\tilde{q}_{n+1, k+1}$ is real-rooted with simple (strictly negative) roots. Moreover, for every $m \ge k + 1$, we have both $\tilde{q}_{n, m} \prec_{\mathrm{str}} \tilde{q}_{n+1, k}$ (inner IH) and $\tilde{q}_{n, m} \prec_{\mathrm{str}} \tilde{q}_{n, k}$ (by $\mathcal{P}(n)$ since $m > k$), so Lemma 1.2(1) yields $\tilde{q}_{n, m} \prec_{\mathrm{str}} \tilde{q}_{n+1, k} + \tilde{q}_{n, k} = \tilde{q}_{n+1, k+1}$.

Now let $1 \le a < b \le n + 1$, and set $S_{a, b} := \sum_{j=a}^{b-1} \tilde{q}_{n, j}$. Every summand $\tilde{q}_{n, j}$ ($a \le j \le b-1$) has degree $\lfloor (n-1)/2 \rfloor$ and satisfies $\tilde{q}_{n, j} \prec_{\mathrm{str}} \tilde{q}_{n+1, a}$ (degree $\lfloor n/2 \rfloor$). Repeated application of Lemma 1.2(2) gives $S_{a, b} \prec_{\mathrm{str}} \tilde{q}_{n+1, a}$. Since $\tilde{q}_{n+1, b} = \tilde{q}_{n+1, a} + S_{a, b}$, Lemma 1.2(3) gives
$$\tilde{q}_{n+1, b} \prec_{\mathrm{str}} \tilde{q}_{n+1, a} \qquad (1 \le a < b \le n + 1).$$

**Step 3 (Real-rootedness of $O_{n+1}$ and $\tilde{q}_{n+1, 1} = O_n \prec_{\mathrm{str}} O_{n+1}$).**
By $\mathcal{P}(n)$ and Lemma 1.3, $O_n \prec_{\mathrm{str}} t \tilde{q}_{n, j} = q_{n, j}$ for every $1 \le j \le n$, while $W(O_n, O_n) = 0$. Since
$$O_{n+1} = (n+1)\,O_n + \sum_{j=1}^n (n + 1 - j)\,q_{n, j}$$
has degree $\lfloor (n+1)/2 \rfloor \in \{\deg O_n, \deg O_n + 1\}$, Lemma 1.1(1) gives $W(O_{n+1}, O_n)(t) = \sum_{j=1}^n (n+1-j) W(q_{n, j}, O_n)(t) > 0$ for all $t \in \mathbb{R}$. By Lemma 1.1(2), $O_{n+1}$ is real-rooted with simple strictly negative roots and
$$\tilde{q}_{n+1, 1} = O_n \prec_{\mathrm{str}} O_{n+1}.$$

**Step 4 (Strict interlacing $\tilde{q}_{n+1, n+1} \prec_{\mathrm{str}} O_{n+1}$ via the Universal Wronskian Identity).**
Examine every term on the right-hand side of Lemma 3.1 for all $t \in \mathbb{R}$:
- Since $O_{n-1} \prec_{\mathrm{str}} O_n$ by $\mathcal{P}(n)$, $O_{n-1}$ and $O_n$ have no common real roots, so
  $$(n+1)\,O_n(t)^2 + \frac{n^2(n+3)}{2}\,O_{n-1}(t)^2 > 0 \qquad \forall t \in \mathbb{R}.$$
- For every $1 \le j \le n$: by $\mathcal{P}(n)$, $\tilde{q}_{n, j} \prec_{\mathrm{str}} O_n$, so $W(t O_n, q_{n, j}) = t^2 W(O_n, \tilde{q}_{n, j}) \ge 0$ by Lemma 1.1(1).
- For every $1 \le k \le n$: by $\mathcal{P}(n)$ and Lemma 1.3, $O_n \prec_{\mathrm{str}} q_{n, k}$, so $W(q_{n, k}, O_n) > 0$ by Lemma 1.1(1).
- For every $1 \le a \le n-1$: by $\mathcal{P}(n-1)$ and Lemma 1.3, $\tilde{q}_{n-1, a} \prec O_{n-1}$ and $O_{n-1} \prec q_{n-1, a}$, so $W(q_{n-1, a}, O_{n-1}) \ge 0$ and $W(t O_{n-1}, q_{n-1, a}) = t^2 W(O_{n-1}, \tilde{q}_{n-1, a}) \ge 0$ by Lemma 1.1(1).

Summing these inequalities gives
$$W(q_{n+1, n+1},\; O_{n+1})(t) > 0 \qquad \forall t \in \mathbb{R}.$$
Because $O_{n+1}$ has simple strictly negative roots and $\deg(q_{n+1, n+1}) = 1 + \lfloor n/2 \rfloor \in \{\deg O_{n+1}, \deg O_{n+1} + 1\}$, Lemma 1.1(2) implies $O_{n+1} \prec_{\mathrm{str}} q_{n+1, n+1} = t\tilde{q}_{n+1, n+1}$. By Lemma 1.3,
$$\tilde{q}_{n+1, n+1} \prec_{\mathrm{str}} O_{n+1}.$$

**Step 5 (Closing the induction via the Sandwich Lemma).**
For every $1 \le k \le n + 1$, Step 2 gives $\tilde{q}_{n+1, n+1} \prec \tilde{q}_{n+1, k} \prec \tilde{q}_{n+1, 1}$, where all three polynomials have the same degree $\lfloor n/2 \rfloor$. Combining this with $\tilde{q}_{n+1, n+1} \prec_{\mathrm{str}} O_{n+1}$ (Step 4) and $\tilde{q}_{n+1, 1} \prec_{\mathrm{str}} O_{n+1}$ (Step 3), Lemma 1.4 yields
$$\tilde{q}_{n+1, k} \prec_{\mathrm{str}} O_{n+1} \qquad (1 \le k \le n + 1).$$

This establishes $\mathcal{P}(n+1)$ and completes the induction. $\blacksquare$
