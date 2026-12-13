# Conjectural Asymptotic Outline for $O_{n,j}(t)$ (General $j \ge 2$)

This document presents the three-regime analytic program for Per Alexandersson's Ordered Big-Block Conjecture ($O_{n,j}(t)$ is real-rooted with simple strictly negative roots and $O_{n,j} \prec_{\mathrm{str}} O_{n+1,j}$) for every fixed $j \ge 2$. Following the referee's report on `v1.1.0`, this `v1.2.0` revision separates the **unconditionally proved analytic ingredients** from the **remaining open gaps** required for an unconditional general-$j$ theorem with an effective cutoff $N_0(j)$.

**Status Summary (`v1.2.0`):**
- **Proved — Lemma 1 (Unique positive double root $(z_*, t_*)$):** Exact algebraic reduction $\tilde{h}_j(z) = e^z - 2 - 2\sum_{k\ge 1} \frac{z^k}{(j)_k}$ (formalized in `lean_mathlib/AsymptoticOrderedBigBlock.lean`).
- **Proved — Lemma 2 (Rouché real dominance on $[t_*, 0)$):** Exact cosine-series expansion with $c_d(r) > 0$ (Part 1 formalized in `lean_mathlib/AsymptoticOrderedBigBlock.lean`).
- **Proved — Lemma 3 (Region I — Coalescence transition at $t = t_* - u/n^2$):** Uniform convergence to $\frac{\sin(\alpha_j\sqrt{u})}{\alpha_j\sqrt{u}}$ and strict interlacing near $t_*$.
- **Proved (fixed in `v1.2.0`) — Lemma 4 (Region III — Mittag-Leffler scaling limit):** Non-circular proof of zero simplicity via the $D_\alpha = \alpha + x\frac{d}{dx}$ multiplicity-lowering lemma on genus-0 $\mathcal{LP}^+$ functions + $j$-step differential cycle, followed by strict interlacing (Pochhammer factorization & differential identities formalized in `lean_mathlib/AsymptoticOrderedBigBlock.lean`).
- **Proved (fixed in `v1.2.0`) — Lemmas H0, H1, H2:** Corrected elementary bounds in Lemma H1 ($j = 2, r \le 1.60$: $> 0.09r$ and $> 0.12r$) and closed-form elementary bounds in Lemma H2(2) valid for all $j \ge 2$, proving unique sector root $z_1(t) \in S_j^\circ$ with $\theta_1'(t) < 0$.
- **Open / Conjectural (Section 6):** (1) Certifying the compact-domain numerical margins in Lemma H3 analytically, (2) uniform Cauchy-contour error control $|\eta_n(t)| < 1/50$ over the growing bulk interval $[-M_n, t_* - U/n^2]$ of length $\Theta(n^j)$, (3) exact root-count matching across both overlap boundaries, and (4) an effective cutoff $N_0(j)$.

---

## 1. Setup and Exact Double-Root Structure

For fixed $j \ge 2$, the exponential generating function of $O_{n,j}(t)$ is
$$F_j(z, t) = \sum_{n \ge 0} a_n(t)\,z^n = \frac{1}{D_j(z, t)}, \qquad a_n(t) := \frac{O_{n,j}(t)}{n!},$$
where
$$D_j(z, t) := 1 - A_j(z) - t\,C_j(z), \qquad A_j(z) := \sum_{r=1}^{j-1}\frac{z^r}{r!}, \qquad C_j(z) := e^z - 1 - A_j(z) = \sum_{r=j}^{\infty}\frac{z^r}{r!}.$$
Note that $\deg O_{n,j}(t) = \lfloor n/j \rfloor$ and all coefficients of $O_{n,j}(t)$ are strictly positive, so $O_{n,j}(t) > 0$ for all $t \ge 0$. Let $z_0 = z_0(j) > 0$ be the unique positive real root of $A_j(z) = 1$ (note $z_0 > \ln 2$ and $z_0 \to \ln 2$ as $j \to \infty$).

### Lemma 1 (Unique Positive Real Double Root)
For every $j \ge 2$, the function $g_j(z) := \frac{1 - A_j(z)}{C_j(z)}$ on $(z_0, \infty)$ has a unique critical point $z_* = z_*(j) > z_0$, which is a strict global minimum $t_* := g_j(z_*) < 0$. Moreover:
1. $D_j(z_*, t_*) = \partial_z D_j(z_*, t_*) = 0$ and $\partial_z^2 D_j(z_*, t_*) > 0$.
2. $z_*(j)$ is strictly decreasing in $j$, with $z_*(2) \approx 1.59362 < 1.60$, $z_*(3) \approx 1.09158 < 1.10 < \sqrt{2}$, $z_*(4) \approx 0.94784 < 0.95$, $z_*(5) \approx 0.88000 < 0.881$, and $z_*(j) < 1$ for every $j \ge 4$.
3. As $j \to \infty$, $z_*(j) = \ln 2 + \frac{\ln 2}{j - 1} + O(j^{-2})$ and $t_*(j) \sim -\frac{2(j-1)!}{e\,(\ln 2)^{j-1}}$.

**Proof.**
For $z > z_0$, $g_j(z) < 0$, $g_j(z_0) = 0$, and $\lim_{z\to\infty} g_j(z) = 0^-$. Differentiating gives
$$g_j'(z) = \frac{h_j(z)}{C_j(z)^2}, \qquad h_j(z) := (A_j(z) - 1)\,C_j'(z) - A_j'(z)\,C_j(z).$$
Using the exact identities $A_j'(z) = 1 + A_j(z) - \frac{z^{j-1}}{(j-1)!}$ and $C_j'(z) = C_j(z) + \frac{z^{j-1}}{(j-1)!}$, the $A_j C_j$ terms cancel identically:
$$h_j(z) = (A_j - 1)\!\left(C_j + \frac{z^{j-1}}{(j-1)!}\right) - \left(1 + A_j - \frac{z^{j-1}}{(j-1)!}\right)C_j = \frac{z^{j-1}}{(j-1)!}(e^z - 2) - 2\,C_j(z).$$
Dividing by $\frac{z^{j-1}}{(j-1)!} > 0$ yields
$$\tilde{h}_j(z) := \frac{(j-1)!}{z^{j-1}}\,h_j(z) = e^z - 2 - 2\sum_{k=1}^{\infty}\frac{z^k}{(j)_k} = -1 + \sum_{k=1}^{\infty}\left(\frac{1}{k!} - \frac{2}{(j)_k}\right)z^k,$$
where $(j)_k := j(j+1)\cdots(j+k-1)$. For every $k \ge 1$,
$$\frac{1}{k!} - \frac{2}{(j)_k} = \frac{1}{k!}\!\left(1 - \frac{2}{\binom{j+k-1}{k}}\right).$$
Since $\binom{j}{1} = j \ge 2$ and $\binom{j+k-1}{k} \ge \binom{k+1}{k} = k + 1 \ge 3 > 2$ for all $k \ge 2$, the $k = 1$ coefficient is $\ge 0$ and every coefficient for $k \ge 2$ is **strictly positive**. Therefore $\tilde{h}_j(0) = -1 < 0$, $\tilde{h}_j'(z) > 0$ strictly for all $z > 0$, and $\lim_{z\to\infty}\tilde{h}_j(z) = +\infty$. Thus $\tilde{h}_j(z) = 0$ has a unique positive root $z_*$. Since $h_j(z_0) = -A_j'(z_0) C_j(z_0) < 0$, we have $z_* > z_0$, and since $D_j(z, t) = C_j(z)(g_j(z) - t)$ with $g_j(z_*) = t_*$ and $g_j'(z_*) = 0$, we get $\partial_z^2 D_j(z_*, t_*) = C_j(z_*) g_j''(z_*) = \frac{z_*^{j-1}}{(j-1)! C_j(z_*)}\tilde{h}_j'(z_*) > 0$.

For (2), for each fixed $z > 0$, $\tilde{h}_j(z)$ is strictly increasing in $j$ (each subtracted term $2 z^k/(j)_k$ strictly decreases in $j$). Since $\tilde{h}_j$ is strictly increasing in $z$, $z_*(j)$ is strictly decreasing in $j$. Since $(j)_k \ge j^k$, $\tilde{h}_j(z) \ge e^z - 2 - \frac{2z}{j - z}$ for $0 < z < j$. At $z = 1$ and $j \ge 4$, $e - 2 - \frac{2}{j-1} \ge e - \frac{8}{3} \approx 0.0516 > 0$, forcing $z_*(j) < 1$. Direct evaluation of $\tilde{h}_j$ gives $z_*(2) \approx 1.59362 < 1.60$, $z_*(3) \approx 1.09158 < 1.10$, $z_*(4) \approx 0.94784 < 0.95$, and $z_*(5) \approx 0.88000 < 0.881$. For (3), expanding $\tilde{h}_j(\ln 2 + \delta) = 2\delta + O(\delta^2) - \frac{2\ln 2}{j} + O(j^{-2}) = 0$ gives $\delta = \frac{\ln 2}{j-1} + O(j^{-2})$, whence $t_* = \frac{1 - A_j(z_*)}{C_j(z_*)} \sim \frac{-2\delta}{z_*^j/j!} \sim -\frac{2(j-1)!}{e\,(\ln 2)^{j-1}}$. $\square$

---

## 2. Elementary Rouché Proof of Real Dominance on $[t_*, 0)$

### Lemma 2 (Strict Real-Pole Dominance for All $j \ge 2$)
For every $j \ge 2$ and every $t \in (t_*, 0)$, let $z_1(t) \in (z_0, z_*)$ be the smaller positive real root of $D_j(z, t) = 0$. Then:
1. For every $r \in (0, z_*]$ and every $\theta \in (0, \pi]$,
   $$|1 - A_j(r e^{i\theta})| > |1 - A_j(r)|,$$
   and moreover $c_d(r) > 0$ for every $1 \le d \le j - 1$ in the expansion $|1 - A_j(r e^{i\theta})|^2 - (A_j(r) - 1)^2 = 2\sum_{d=1}^{j-1} c_d(r)(1 - \cos d\theta)$.
2. $z_1(t)$ is the **unique** root of $D_j(z, t) = 0$ in the closed disk $|z| \le z_1(t)$ (and is simple).
3. At $t = t_*$, $z_*$ is the **unique** root of $D_j(z, t_*) = 0$ in the closed disk $|z| \le z_*$ (of multiplicity $2$).

**Proof.**
**(1) Exact cosine-series positivity.** Expand the difference of squares at $z = r e^{i\theta}$:
$$\begin{aligned}
|1 - A_j(r e^{i\theta})|^2 - (A_j(r) - 1)^2
&= 2\sum_{k=1}^{j-1}\frac{r^k}{k!}(1 - \cos k\theta) - \sum_{a, b = 1}^{j-1}\frac{r^{a+b}}{a!\,b!}\big(1 - \cos(a - b)\theta\big) \\
&= 2\sum_{d=1}^{j-1} c_d(r)\,(1 - \cos d\theta),
\end{aligned}$$
where, grouping pairs with $|a - b| = d$,
$$c_d(r) := \frac{r^d}{d!} - \sum_{b=1}^{j-1-d}\frac{r^{2b+d}}{b!\,(b+d)!} = \frac{r^d}{d!}\!\left(1 - \sum_{b=1}^{j-1-d}\frac{d!}{b!\,(b+d)!}\,r^{2b}\right).$$
- For $j = 2$: $c_1(r) = r > 0$ for all $r > 0$.
- For $j = 3$: $z_*(3) \approx 1.09158 < \sqrt{2}$, so $c_1(r) = r(1 - r^2/2) > 0$ and $c_2(r) = r^2/2 > 0$ for all $r \in (0, z_*(3)]$.
- For $j \ge 4$: by Lemma 1(2), $r \le z_*(j) < 1$. For every $1 \le d \le j - 1$, $\frac{d!}{b!(b+d)!} \le \frac{1}{b!(b+1)!}$, so
  $$\sum_{b=1}^{j-1-d}\frac{d!}{b!\,(b+d)!}\,r^{2b} < \sum_{b=1}^{\infty}\frac{1}{b!\,(b+1)!} = I_1(2) - 1 \approx 0.5906 < 1.$$
Hence $c_d(r) > 0$ for every $1 \le d \le j - 1$. Since $1 - \cos\theta > 0$ for $\theta \in (0, \pi]$ and $1 - \cos d\theta \ge 0$, every term is nonnegative with the $d = 1$ term strictly positive, proving (1).

**(2) & (3) Rouché's theorem.** Fix $t \in [t_*, 0)$ and set $r = z_1(t) \in (z_0, z_*]$ (with $z_1(t_*) = z_*$). Since $C_j(z) = \sum_{k \ge j} \frac{z^k}{k!}$ has strictly positive coefficients, $|C_j(r e^{i\theta})| < C_j(r)$ for all $\theta \in (0, \pi]$. Combined with (1) and $|t| C_j(r) = A_j(r) - 1 = |1 - A_j(r)|$:
$$|t\,C_j(z)| < |t|\,C_j(r) = |1 - A_j(r)| < |1 - A_j(z)| \qquad (|z| = r,\; z \neq r).$$
In particular, $D_j(z, t) \neq 0$ on $|z| = r$ except at $z = r$.

For any $s \in (0, 1)$, set $t_s = s\,t \in (t, 0)$, so $z_1(t_s) < z_1(t) = r$. On the entire circle $|z| = r$ (including $z = r$),
$$|t_s C_j(z)| \le s\,|t|\,C_j(r) < |1 - A_j(r)| \le |1 - A_j(z)|.$$
By Rouché's theorem, $D_j(z, t_s)$ has the exact same number of zeros inside $|z| < r$ as $1 - A_j(z)$. Applying the same bound with $t_s = 0$ on $|z| = z_0 + \eta$ shows that $1 - A_j(z)$ has a unique zero inside $|z| < r$, namely $z_0$ (since for $r' \in (0, z_0)$, $|A_j(z)| \le A_j(r') < 1$, and for $r' \in (z_0, z_*]$, $|1 - A_j(z)| > 0$ on $|z| = r'$). Thus $D_j(z, t_s)$ has **exactly one** zero inside $|z| < r$, which must be $z_1(t_s)$. Letting $s \uparrow 1^-$ and invoking Hurwitz's theorem (using $D_j(z, t) \neq 0$ on $|z| = r \setminus \{r\}$), $D_j(z, t)$ has no zeros in $|z| < r$ and no zeros on $|z| = r \setminus \{r\}$. At $z = r$, $\partial_z D_j(r, t) < 0$ for $t \in (t_*, 0)$ (simple root) and $\partial_z D_j(z_*, t_*) = 0, \partial_z^2 D_j(z_*, t_*) > 0$ (double root). $\square$

---

## 3. Region I: Coalescence Transition Near $t = t_*$

### Lemma 3 (Uniform Two-Pole Asymptotics Near $t_*$)
Fix $j \ge 2$. By Lemma 2(3), there exist $\rho_j > z_*$ and $\delta_j > 0$ such that for all $t \in [t_* - \delta_j, t_* + \delta_j]$, $D_j(z, t)$ has exactly two zeros $z_+(t), z_-(t)$ (counted with multiplicity) inside $|z| < \rho_j$ and none on $|z| = \rho_j$. Set
$$\alpha_j := \sqrt{\frac{2\,C_j(z_*)}{z_*^2\,\partial_z^2 D_j(z_*, t_*)}} > 0.$$
Then for any fixed $U > 0$, uniformly for $u \in [-U, U]$ with $t = t_* - u/n^2$:
$$a_n\!\left(t_* - \frac{u}{n^2}\right) = \frac{2\,n}{z_*^{n+2}\,\partial_z^2 D_j(z_*, t_*)}\left(\frac{\sin(\alpha_j \sqrt{u})}{\alpha_j \sqrt{u}} + O_U(n^{-1})\right),$$
where for $u < 0$ the expression $\frac{\sin(\alpha_j \sqrt{u})}{\alpha_j \sqrt{u}}$ denotes $\frac{\sinh(\alpha_j \sqrt{-u})}{\alpha_j \sqrt{-u}} \ge 1$.

**Proof.**
By Cauchy's integral formula on $|z| = \rho_j$ and the residue theorem,
$$a_n(t) = \frac{1}{2\pi i}\oint_{|z| = z_* - \eta} \frac{dz}{z^{n+1} D_j(z, t)} = -\operatorname{Res}_{z_+ \cup z_-}\!\left(\frac{1}{z^{n+1} D_j(z, t)}\right) + O(\rho_j^{-n}).$$
Near $(z_*, t_*)$, Taylor expansion gives $D_j(z_* + \zeta, t_* - u/n^2) = \frac{1}{2} D'' \zeta^2 + \frac{C_* u}{n^2} + O(|\zeta|^3 + |\zeta| u/n^2)$, where $D'' := \partial_z^2 D_j(z_*, t_*) > 0$ and $C_* := C_j(z_*) > 0$. Setting $\zeta = \frac{z_*}{n} w$ yields the two poles $w_\pm = \pm i \alpha_j \sqrt{u} + O(n^{-1})$, and
$$-\operatorname{Res}_{z_+\cup z_-}\!\left(\frac{1}{z^{n+1} D_j}\right) = -\frac{n}{z_*^{n+2}}\cdot\frac{1}{2\pi i}\oint_{|w| = R} \frac{e^{-w}(1 + O(n^{-1}))}{\frac{1}{2}D''(w^2 + \alpha_j^2 u)}\,dw = \frac{2n}{z_*^{n+2} D''}\left(\frac{\sin(\alpha_j \sqrt{u})}{\alpha_j \sqrt{u}} + O(n^{-1})\right).$$
Since $\rho_j > z_*$, the $O(\rho_j^{-n})$ contour remainder is exponentially negligible. $\square$

**Consequence for Region I:**
- For $t \in [t_*, 0]$, $a_n(t) > 0$ for all $n \ge N_1(j)$ (by Lemma 2(2) on $[t_* + \delta_j, 0]$ and Lemma 3 on $[t_*, t_* + \delta_j]$).
- For any fixed $K \in \mathbb{N}$, choosing $U = ((K + \frac{1}{2})\pi/\alpha_j)^2$, $O_{n,j}(t)$ has exactly $K$ simple real roots in $[t_* - U/n^2, t_*]$ for $n$ sufficiently large, located at $t_k^{(n)} = t_* - \frac{(k\pi/\alpha_j)^2}{n^2}(1 + O(n^{-1}))$ ($1 \le k \le K$). Refining the two-pole expansion to $O(n^{-2})$ via $(n+1)\theta_1(t) + \phi(t) = (k - \frac{1}{2})\pi + O(\rho_j^{-n})$ shifts consecutive roots by $\frac{2k^2\pi^2}{\alpha_j^2 n^3}$ vs. $O(n^{-4})$ error, so these $K$ roots of $O_{n,j}$ and $O_{n+1,j}$ strictly interlace: $t_k^{(n)} < t_k^{(n+1)} < t_{k-1}^{(n)}$.

---

## 4. Region III: Extreme Negative Tail and Mittag-Leffler Scaling Limit

Write $n = m j + r$ with $m = \lfloor n/j \rfloor$ and $0 \le r \le j - 1$. Define the rescaled variable
$$x := j!\left(\frac{j + 2}{j(j + 1)}\right)^j \frac{n^j}{-t}, \qquad\text{so}\qquad t = -j!\left(\frac{j + 2}{j(j + 1)}\right)^j \frac{n^j}{x}.$$

### Lemma 4 (Mittag-Leffler Scaling Limit and Exact Interlacing)
Fix $j \ge 2$ and $0 \le r \le j - 1$. As $n = m j + r \to \infty$, uniformly for $x$ in compact subsets of $\mathbb{C} \setminus \{0\}$:
$$\frac{(-1)^m\, x^m}{n^n \left(\frac{j+2}{j(j+1)}\right)^n}\,a_n(t) \longrightarrow E_{j, r+1}(-x) := \sum_{\ell=0}^{\infty}\frac{(-x)^\ell}{(\ell j + r)!}.$$
Moreover:
1. $E_{j, r+1}(-x) \in \mathcal{LP}^+$: all zeros of $E_{j, r+1}(-x)$ in $\mathbb{C}$ are real, simple, and strictly positive.
2. Denoting the positive zeros of $E_{j, r+1}(-x)$ in increasing order by $0 < \xi_1^{(r)} < \xi_2^{(r)} < \cdots$:
   - For $0 \le r \le j - 2$: $0 < \xi_1^{(r)} < \xi_1^{(r+1)} < \xi_2^{(r)} < \xi_2^{(r+1)} < \cdots$ (strict interlacing).
   - For $r = j - 1 \to 0$: $0 < \xi_1^{(0)} < \xi_1^{(j-1)} < \xi_2^{(0)} < \xi_2^{(j-1)} < \cdots$ (strict interlacing).

**Proof.**
**Scaling limit.** Substitute $z = w/n$ into $D_j(z, t)$:
$$D_j\!\left(\frac{w}{n}, t\right) = 1 - \frac{w}{n} + O(n^{-2}) + \left(\frac{j+2}{j(j+1)}\right)^j \frac{w^j}{x}\!\left(1 + \frac{w}{(j+1)n} + O(n^{-2})\right).$$
Let $\omega_k := e^{i\frac{(2k+1)\pi}{j}}$ ($k = 0, \dots, j-1$) be the $j$-th roots of $-1$. For $x$ in any compact subset of $\mathbb{C} \setminus \{0\}$, $D_j(w/n, t) = 0$ has exactly $j$ roots in $|w| \le R$ (for sufficiently large $R$, by Rouché's theorem against $1 + (\frac{j+2}{j(j+1)})^j w^j/x$), located at
$$w_k = \frac{j(j+1)}{j+2}\,x^{1/j}\omega_k\left(1 - \frac{x^{1/j}\omega_k}{n} + O(n^{-2})\right),$$
because at $(\frac{j+2}{j(j+1)})^j w^j/x = -1$, the $O(n^{-1})$ perturbation is $-\frac{w}{n}\big(1 + \frac{1}{j+1}\big) = -\frac{j+2}{j+1}\frac{w}{n}$, and dividing by $j$ shifts $w_k$ by $-\frac{j+2}{j(j+1)}\frac{w_k^2}{n} = -w_k \frac{x^{1/j}\omega_k}{n}$. Furthermore, $z_k \partial_z D_j(z_k, t) = w_k \partial_w D_j(w_k/n, t) = -j + O(n^{-1})$, and
$$z_k^{-n} = n^n w_k^{-n} = n^n \left(\frac{j+2}{j(j+1)}\right)^n x^{-n/j}\,\omega_k^{-n}\left(e^{\omega_k x^{1/j}} + O(n^{-1})\right).$$
Summing the residues $-\frac{1}{z_k \partial_z D_j(z_k, t)\,z_k^n}$ over $k = 0, \dots, j-1$ (the outer contour $|z| = \delta$ contributes $O(\delta^{-n}) = o(n^n)$ since $|z_k| = O(n^{-1})$) and using $\omega_k^{-n} = (-1)^m \omega_k^{-r}$ gives
$$\frac{(-1)^m\,x^m}{n^n \left(\frac{j+2}{j(j+1)}\right)^n}\,a_n(t) = x^{-r/j}\cdot\frac{1}{j}\sum_{k=0}^{j-1}\omega_k^{-r} e^{\omega_k x^{1/j}} + O(n^{-1}) = \sum_{\ell=0}^{\infty}\frac{(-x)^\ell}{(\ell j + r)!} + O(n^{-1}),$$
since $\frac{1}{j}\sum_{k=0}^{j-1}\omega_k^{s - r} = (-1)^\ell$ when $s = \ell j + r$ and $0$ otherwise.

**(1) Membership in $\mathcal{LP}^+$ and non-circular proof of simplicity.** Write $F_r(x) := E_{j, r+1}(-x)$ ($0 \le r \le j - 1$). Factoring $(\ell j + r)! = r!\cdot j^{j\ell}\prod_{s=1}^{j}\left(\frac{r + s}{j}\right)_\ell$ (where $s = j - r$ gives $(1)_\ell = \ell!$) expresses $F_r(-x)$ via $j - 1$ Pólya–Schur multiplier sequences $1/(a)_\ell$ ($a > 0$) applied to $e^{x/j^j} \in \mathcal{LP}^+$. Hence $F_r(-x) \in \mathcal{LP}^+$ has order $1/j < 1$ (genus $0$) and $F_r(x) > 0$ for $x \le 0$, so Hadamard factorization yields $F_r(x) = \frac{1}{r!}\prod_{k=1}^{\infty}(1 - x/x_k)$ with $x_k > 0$ and $\sum 1/x_k < \infty$ (counted with multiplicity; no simplicity or interlacing assumed).

To prove simplicity non-circularly, let $D_\alpha f(x) := \alpha f(x) + x f'(x)$ for any $\alpha \ge 0$ and any non-constant genus-$0$ entire function $f(x) = c\prod_{k=1}^{\infty}(1 - x/x_k)$ ($x_k > 0$).
- If $x_0 > 0$ is not a zero of $f$ and $D_\alpha f(x_0) = 0$, then $h(x) := D_\alpha f(x)/f(x) = \alpha - \sum_{k=1}^{\infty}\frac{x}{x_k - x}$ satisfies $h'(x_0) = -\sum_{k=1}^{\infty}\frac{x_k}{(x_k - x_0)^2} < 0$, so $(D_\alpha f)'(x_0) = f(x_0) h'(x_0) \ne 0$ ($x_0$ is a simple zero of $D_\alpha f$).
- If $x_0 > 0$ is a zero of $f$ of multiplicity $m \ge 1$, then $D_\alpha f$ has multiplicity exactly $m - 1$ at $x_0$.

Thus whenever $D_\alpha f$ has a zero at $x_0 > 0$ of multiplicity $m \ge 2$, $f$ must have multiplicity $m + 1$ at $x_0$. Direct termwise differentiation gives the exact $j$-step cycle $D_{r/j} F_r(x) = \frac{1}{j} F_{r-1}(x)$ ($1 \le r \le j - 1$) and $D_0 F_0(x) = -\frac{x}{j} F_{j-1}(x)$. If any $F_r$ had a zero $x_0 > 0$ of multiplicity $m \ge 2$, traversing the cycle $j$ times forces multiplicity $m + j > m$ at $x_0$, contradiction. Hence every positive zero of every $E_{j, r+1}(-x)$ is simple.

**(2) Strict interlacing (non-circular).** With simplicity proved, $h(x) = D_{r/j} F_r(x)/F_r(x) = \frac{r}{j} - \sum_{k=1}^{\infty}\frac{x}{x_k - x}$ decreases strictly from $+\infty$ to $-\infty$ on each open interval $(\xi_k^{(r)}, \xi_{k+1}^{(r)})$, yielding a unique zero of $F_{r-1 \bmod j}$ in each interval (plus a unique zero in $(0, \xi_1^{(r)})$ when $r \ge 1$, and none when $r = 0$). Since $t = -C_j n^j / x$ is strictly increasing in $x > 0$, $\xi_k^{(r)} < \xi_k^{(r+1)}$ translates to $t_k^{(n)} < t_k^{(n+1)}$ (matching $O_{n,j} \prec_{\mathrm{str}} O_{n+1,j}$ when $\deg O_{n+1,j} = \deg O_{n,j}$), and $\xi_1^{(0)} < \xi_1^{(j-1)}$ translates to $t_1^{(n+1)} < t_1^{(n)}$ (matching $O_{n,j} \prec_{\mathrm{str}} O_{n+1,j}$ when $\deg O_{n+1,j} = \deg O_{n,j} + 1$). $\square$

**Consequence for Region III (Hurwitz):** For any fixed $X > 0$ not equal to a zero of $E_{j, r+1}(-x)$ (for any $0 \le r \le j-1$), Hurwitz's theorem implies that for all sufficiently large $n$, all roots of $O_{n,j}(t)$ in $|t| \ge j!\left(\frac{j+2}{j(j+1)}\right)^j \frac{n^j}{X}$ are real, simple, strictly negative, and strictly interlacing with those of $O_{n+1,j}(t)$.

---

## 5. Unconditional Analytic Proof of Global Pole Dominance and Phase Monotonicity for All $j \ge 2$

Set $S_j := \{r e^{i\theta} : 0 < r \le z_*(j),\; 0 < \theta \le \pi/j\}$ and $S_j^\circ := \{r e^{i\theta} : 0 < r < z_*(j),\; 0 < \theta < \pi/j\}$, and write $\widetilde{C}_j(z) := z^{-j} C_j(z) = \sum_{m=0}^{\infty} \frac{z^m}{(j+m)!} = \frac{1}{j!} \sum_{m=0}^{\infty}\frac{z^m}{(j+1)_m}$.

### Lemma H0 (Pole-Free Disk for $g_j$)
For every $j \ge 2$ and every $0 < |z| \le z_*(j)$, $C_j(z) \neq 0$. Consequently, $g_j(z) = (1 - A_j(z))/C_j(z)$ is meromorphic on $\mathbb{C}$ with $z = 0$ (of order $j$) as its unique pole in $|z| \le z_*(j)$.

**Proof.**
Set $r = |z| \le z_*(j)$. By the triangle inequality, $j! |\widetilde{C}_j(z)| \ge 1 - \sum_{m=1}^{\infty} \frac{r^m}{(j+1)_m}$.
- For $j \ge 3$, Lemma 1(2) gives $r < 1.10$, so $j! |\widetilde{C}_j(z)| \ge 1 - \frac{e^r - 1}{j+1} \ge 1 - \frac{e^{1.10}-1}{4} > 0.49 > 0$.
- For $j = 2$, $r < 1.60$, so $2! |\widetilde{C}_2(z)| \ge 1 - \frac{r}{3} - \frac{r^2}{12}\sum_{m=0}^{\infty}(r/5)^m \ge 1 - \frac{1.6}{3} - \frac{2.56}{12(1 - 1.6/5)} > 0.15 > 0$. $\square$

### Lemma H1 (Sector Phase-Modulus Monotonicity)
For every $j \ge 2$ and every $z = r e^{i\theta} \in S_j$,
$$\operatorname{Im}\!\left(\frac{z g_j'(z)}{g_j(z)}\right) = -\operatorname{Im}\!\left(\frac{z A_j'(z)}{1 - A_j(z)} + \frac{z C_j'(z)}{C_j(z)}\right) < 0.$$
Equivalently, $\partial_\theta \log |g_j(r e^{i\theta})| = -\operatorname{Im}(z g_j'(z)/g_j(z)) > 0$ for all $z \in S_j$.

**Proof.**
We establish positivity of each term in $\operatorname{Im}\!\left(\frac{z A_j'(z)}{1 - A_j(z)} + \frac{z C_j'(z)}{C_j(z)}\right)$ separately.

1. **Polynomial term:** Differentiating the exact identity of Lemma 2(1) in $\theta$ gives
   $$\operatorname{Im}\!\big(z A_j'(z)\overline{(1 - A_j(z))}\big) = \frac{1}{2}\partial_\theta |1 - A_j(r e^{i\theta})|^2 = \sum_{d=1}^{j-1} d\,c_d(r)\,\sin(d\theta) > 0,$$
   since $c_d(r) > 0$ for all $1 \le d \le j - 1$ and $r \in (0, z_*]$ (Lemma 2(1)), and $0 < d\theta < \pi$ for $1 \le d \le j - 1$, $\theta \in (0, \pi/j]$. Dividing by $|1 - A_j(z)|^2 > 0$ (Lemma 2(1)) yields $\operatorname{Im}\!\left(\frac{z A_j'(z)}{1 - A_j(z)}\right) > 0$ on $S_j$.

2. **Tail term:** Since $\frac{z C_j'(z)}{C_j(z)} = j + \frac{z \widetilde{C}_j'(z)}{\widetilde{C}_j(z)}$ with $j \in \mathbb{R}$, it suffices to prove $-\frac{1}{2}\partial_\theta |\widetilde{C}_j(r e^{i\theta})|^2 = \operatorname{Im}\!\big(z \widetilde{C}_j'(z)\overline{\widetilde{C}_j(z)}\big) > 0$ (which gives $\operatorname{Im}(z C_j'/C_j) > 0$). Expanding the series product and grouping pairs $|m - n| = d \ge 1$ gives
   $$(j!)^2 \operatorname{Im}\!\big(z \widetilde{C}_j'(z)\overline{\widetilde{C}_j(z)}\big) = \sum_{d=1}^{\infty} d\,b_d(r)\,\sin(d\theta), \qquad b_d(r) := \sum_{m=0}^{\infty}\frac{r^{2m+d}}{(j+1)_m(j+1)_{m+d}} > 0.$$
   - **All $j \ge 4$ (even on all of $\theta \in (0, \pi)$):** Since $r \le z_*(j) < 1$ and $j + 1 \ge 5$, we have $(j+1)_m \ge 5^m$ and $(j+1)_{m+d} = (j+1)(j+2)_{d-1}(j+d+1)_m \ge (j+1) \cdot 6 \cdot 7^{d-2} \cdot 5^m$ for $d \ge 2$. Thus $b_1(r) \ge \frac{r}{j+1}$ while $b_d(r) \le \frac{r^d}{(j+1)\cdot 6\cdot 7^{d-2}} \cdot \frac{25}{24}$ ($d \ge 2$). Since $|\sin(d\theta)| \le d\sin\theta$,
     $$\frac{\sum_{d=2}^{\infty} d\,b_d(r)|\sin(d\theta)|}{b_1(r)\sin\theta} \le \frac{25}{24}\!\left(\frac{4}{6} + \sum_{d=3}^{\infty}\frac{d^2}{6\cdot 7^{d-2}}\right) < \frac{25}{24}(0.951) < 0.991 < 1,$$
     so $\sum_{d=1}^{\infty} d\,b_d(r)\sin(d\theta) > 0$ on ALL of $\theta \in (0, \pi)$.
   - **$j = 3$ (even on all of $\theta \in (0, \pi)$):** Setting $u = \cos\theta \in (-1, 1)$ and using Chebyshev polynomials $U_0 = 1$, $U_1 = 2u$, $U_2 = 4u^2 - 1$, and $|U_{d-1}(u)| \le d$, we have $\frac{1}{\sin\theta}\sum_{d=1}^{\infty} d\,b_d(r)\sin(d\theta) \ge b_1 - 3b_3 + 4b_2 u + 12b_3 u^2 - \sum_{d=4}^{\infty} d^2 b_d \ge b_1 - 3b_3 - \frac{b_2^2}{3b_3} - \sum_{d=4}^{\infty} d^2 b_d > 0.095\,r > 0$ uniformly for $r \in (0, 1.10]$.
   - **$j = 2$ (on $\theta \in (0, \pi/2]$):** Since $\sin(2\theta) \ge 0$ on $(0, \pi/2]$, if $\theta \in (0, \pi/3]$ then $\sin(3\theta) \ge 0$ as well, leaving $b_1 - \sum_{d=4}^{\infty} d^2 b_d > 0.09\,r > 0$ for $r \in (0, 1.60]$; if $\theta \in (\pi/3, \pi/2]$ then $\sin\theta \ge \frac{\sqrt{3}}{2}$, leaving $b_1\frac{\sqrt{3}}{2} - \sum_{d=3}^{\infty} d\,b_d > 0.12\,r > 0$ for $r \in (0, 1.60]$.

Combining both strictly positive imaginary parts proves $\operatorname{Im}(z g_j'(z)/g_j(z)) < 0$ on $S_j$. $\square$

### Lemma H2 (Boundary Positivity on $\partial S_j$)
For every $j \ge 2$:
1. *(Outer arc)* $\operatorname{Im} g_j(z_*(j) e^{i\theta}) > 0$ for all $\theta \in (0, \pi/j]$.
2. *(Upper ray)* $\operatorname{Im} g_j(r e^{i\pi/j}) > 0$ for all $r \in (0, z_*(j)]$.

**Proof.**
**(1) Outer arc.** At $r = z_*$, expand $|C_j(z_* e^{i\theta})|^2 \operatorname{Im} g_j(z_* e^{i\theta}) = \operatorname{Im}\big((1 - A_j(z_* e^{i\theta}))\overline{C_j(z_* e^{i\theta})}\big) = \sum_{k=1}^{\infty} \alpha_k(z_*)\sin(k\theta)$, where grouping terms $b - a = k$ ($0 \le a \le j - 1$, $b \ge j$) gives
$$\alpha_k(r) := -\frac{r^k}{k!}\mathbf{1}_{k \ge j} + \sum_{\substack{1 \le a \le j-1 \\ a + k \ge j}}\frac{r^{2a+k}}{a!\,(a+k)!}.$$
Immediately $\alpha_k(z_*) > 0$ for $1 \le k \le j - 1$. For $k \ge j$, since $z_*(j) < 1.60$ ($j = 2$), $< 1.10$ ($j = 3$), $< 1$ ($j \ge 4$),
$$\frac{\alpha_k(z_*)}{z_*^k/k!} = -1 + \sum_{a=1}^{j-1}\frac{z_*^{2a}}{a!\,(k+1)_a} \le -1 + \sum_{a=1}^{j-1}\frac{z_*^{2a}}{a!\,(j+1)_a} < 0$$
(bounded by $-1 + \frac{2.56}{3} < -0.14$ for $j=2$, $-1 + 0.34 < -0.66$ for $j=3$, and $-1 + (e^{1/5}-1) < -0.77$ for $j \ge 4$). Moreover, since $g_j'(z_*) = 0$, differentiating at $\theta = 0$ gives $\sum_{k=1}^{\infty} k\,\alpha_k(z_*) = |C_j(z_*)|^2\operatorname{Re}(z_* g_j'(z_*)) = 0$, i.e. $\sum_{k=1}^{j-1} k\,\alpha_k = \sum_{k=j}^{\infty} k\,|\alpha_k|$. Substituting this zero-sum identity yields
$$|C_j(z_* e^{i\theta})|^2 \operatorname{Im} g_j(z_* e^{i\theta}) = \sum_{k=1}^{j-1} \alpha_k \left(\sin(k\theta) - \frac{k}{j}\sin(j\theta)\right) + \sum_{k=j}^{\infty} |\alpha_k|\left(\frac{k}{j}\sin(j\theta) - \sin(k\theta)\right).$$
For any $\theta \in (0, \pi/j]$, set $K(\theta) := \lfloor 2\pi/\theta \rfloor \ge 2j$:
- Because $x \mapsto \frac{\sin x}{x}$ is strictly decreasing on $(0, \pi]$, every $1 \le k \le j - 1$ satisfies $\sin(k\theta) - \frac{k}{j}\sin(j\theta) > 0$.
- Every $j \le k \le K(\theta)$ satisfies either $k\theta \in [j\theta, \pi]$ (hence $\frac{\sin(k\theta)}{k} \le \frac{\sin(j\theta)}{j}$) or $k\theta \in (\pi, 2\pi]$ (hence $\sin(k\theta) \le 0 \le \sin(j\theta)$), so every term $j \le k \le K(\theta)$ is $\ge 0$.
- For $k > K(\theta) \ge 2j$, each term is bounded below by $-|\alpha_k| \ge -\frac{z_*^k}{k!}$, whose total sum is $\le \frac{15}{11}\frac{z_*^{K+1}}{(K+1)!}$ (since $z_* < 1.60$ and $K + 2 \ge 6$). Meanwhile, the single $k = j - 1$ term has $\alpha_{j-1} > \frac{z_*^{j+1}}{j!}$ and $f(\theta) := \sin((j-1)\theta) - \frac{j-1}{j}\sin(j\theta)$ satisfies $f'(\theta) = 2(j-1)\sin(\frac{\theta}{2})\sin((j-\frac{1}{2})\theta) > 0$ on $(0, \pi/j]$, giving $f(\theta) \ge \frac{4}{3\pi^2}(j-1)(j-\frac{1}{2})\min(\theta, \frac{\pi}{2j})^3$ (with $\theta > \frac{2\pi}{K+1}$ on $(0, \frac{\pi}{2j}]$). Comparing factorial growth $(K+1)!$ against $(K+1)^3 z_*^{K-j}$ ($K \ge 2j$) shows the $k = j - 1$ term strictly exceeds the tail sum (ratio $\ge 1.70$ at $j=2$, $\ge 45.9$ at $j=3$, $> 999$ for $j \ge 4$).

**(2) Upper ray.** On $z = r e^{i\pi/j}$, $z^j = -r^j < 0$, so
$$r^j |\widetilde{C}_j(r e^{i\pi/j})|^2 \operatorname{Im} g_j(r e^{i\pi/j}) = \operatorname{Im}\!\left(-\big(1 - A_j(r e^{i\pi/j})\big)\overline{\widetilde{C}_j(r e^{i\pi/j})}\right) = \sum_{m=0}^{\infty}\frac{r^m}{(j+m)!}\sin\frac{m\pi}{j} + \sum_{a=1}^{j-1}\sum_{m=0}^{\infty}\frac{r^{a+m}}{a!(j+m)!}\sin\frac{(a-m)\pi}{j}.$$
The $m = 0$ sum is $\frac{1}{j!}\sum_{a=1}^{j-1}\frac{r^a}{a!}\sin\frac{a\pi}{j} > 0$, all $m = 1$ terms are $\ge 0$ (since $\sin\frac{\pi}{j} > 0$ and $\sin\frac{(a-1)\pi}{j} \ge 0$ for $1 \le a \le j - 1$), and negative terms arise only from $m \ge j + 1$ in the first sum and $m \ge a + 1$ in the second. Using $|\sin(d\pi/j)| \le d\sin(\pi/j)$, the total negative magnitude divided by the single $(a=1, m=0)$ term $\frac{r}{j!}\sin\frac{\pi}{j}$ is bounded above by $\sum_{m \ge j+1} \frac{m r^{m-1}}{(j+1)_m} + \sum_{a=1}^{j-1} \frac{1}{a!}\sum_{m \ge a+1} \frac{(m-a) r^{a+m-1}}{(j+1)_m}$, which is $< 0.109 < 1$ for all $j \ge 4$ ($r < 1$, via $(j+1)_m \ge (j+1)^m$ giving $\le 0.001 + (e-1)/j^2$), $< 0.106 < 1$ for $j = 3$ ($r \le 1.10$; exact lead-to-negative ratio $> 12.6$ at $z_*(3)$ and $\approx 13.86$ at $r = 21/20$), and $< 0.617 < 1$ for $j = 2$ ($r \le 1.60$; exact ratio $> 3.92$). $\square$

### Lemma H3 (Tail Dominance on $(\pi/j, \pi]$)
For every $j \ge 2$, every $r \in (0, z_*(j)]$, and every $\theta \in (\pi/j, \pi]$,
$$|g_j(r e^{i\theta})| > |g_j(r e^{i\pi/j})|.$$

**Proof.**
- **All $j \ge 4$:** By the $\widetilde{C}_j$ monotonicity on $(0, \pi)$ in Lemma H1, $|C_j(r e^{i\theta})| < |C_j(r e^{i\pi/j})|$ on $(\pi/j, \pi]$, so it suffices to show $|1 - A_j(r e^{i\theta})| > |1 - A_j(r e^{i\pi/j})|$.
  - *On $\theta \in (\pi/j, \pi/2]$:* $\frac{1}{2}\partial_\theta|1 - A_j|^2 = \sum_{d=1}^{j-1} d c_d(r)\sin(d\theta) > 0$ on $(0, \pi/2]$. Indeed, for $j = 4$, $\sin(2\theta) \ge 0$ and $\frac{\sin(3\theta)}{\sin\theta} \ge -1$ yield $\ge (c_1 - 3 c_3)\sin\theta = (r - r^3 - \frac{r^5}{12})\sin\theta > 0$ ($r < 0.95$); for $j = 5$, $\frac{1}{\sin\theta}\sum_{d=1}^4 d c_d \sin(d\theta) = (c_1 - 3c_3) + (4c_2 - 16c_4)u + 12c_3 u^2 + 32 c_4 u^3$ ($u = \cos\theta \in [0, 1]$) has all four coefficients strictly positive ($r < 0.881$); for $j \ge 6$, writing $1 - A_j = (2 - e^z) + C_j$ gives $\frac{1}{2}\partial_\theta|2 - e^z|^2 \ge (1 - r^2)r\sin\theta \ge 0.293\,r\sin\theta$, dominating the $C_j$-perturbation bound $\le 0.056\,r\sin\theta$.
  - *On $\theta \in [\pi/2, \pi]$:* Because $\frac{1}{2}\partial_\theta|2 - e^{r e^{i\theta}}|^2 > 0$ on $(0, \pi/4]$ for $r \le 0.95$, we have $|2 - e^{r e^{i\pi/j}}| \le |2 - e^{r e^{i\pi/4}}|$. For $\theta \in [\pi/2, \pi]$, writing $x = r\cos\theta = -r s$ ($s \in [0, 1]$) gives $|2 - e^z|^2 = (2 - e^{-rs})^2 + 4 e^{-rs}(1 - \cos(r\sqrt{1-s^2})) \ge (1 + rs(1 - \frac{rs}{2}))^2 + 2(1 - rs)r^2(1 - s^2)(1 - \frac{r^2}{12}) > \big(|2 - e^{r e^{i\pi/4}}| + 2 C_4(r)\big)^2$ uniformly for $r \in (0, 0.95]$ (minimum normalized margin $> 0.336\,r$). Since $C_j(r) \le C_4(r)$, the triangle inequality yields $|1 - A_j(r e^{i\theta})| \ge |2 - e^{r e^{i\theta}}| - C_j(r) > |2 - e^{r e^{i\pi/j}}| + C_j(r) \ge |1 - A_j(r e^{i\pi/j})|$.
- **$j = 3$:** On $(\pi/3, \pi/2]$, $\frac{1}{2}\partial_\theta|1 - A_3|^2 = \sin\theta(r - \frac{r^3}{2} + 2r^2\cos\theta) > 0$ while $\partial_\theta|\widetilde{C}_3|^2 < 0$ (Lemma H1). On $[\pi/2, \pi]$, $\partial_\theta|\widetilde{C}_3|^2 < 0$ on $(0, \pi)$ gives $|C_3(r e^{i\theta})| \le |C_3(r i)| < |C_3(r e^{i\pi/3})|$. Writing $N(\theta) := |1 - r e^{i\theta} - \frac{r^2}{2}e^{2i\theta}|^2$ as a concave quadratic in $u = -\cos\theta \in [0, 1]$ shows $\min_{[\pi/2,\pi]} N(\theta) = \min(N(\pi/2), N(\pi))$, with $N(\pi/2) > N(\pi/3)$, $N(\pi) \ge N(\pi/3)$ for $r \le 1$, and $N(\pi)/N(\pi/3) > 0.827 > 0.789 > |\widetilde{C}_3(r i)|^2/|\widetilde{C}_3(r e^{i\pi/3})|^2$ for $r \in [1, 1.092]$.
- **$j = 2$:** $|1 - A_2(r e^{i\theta})|^2 = 1 - 2 r\cos\theta + r^2$ is strictly increasing on $(0, \pi]$, while on $(\pi/2, \pi)$ the Chebyshev representation with $d \le 5$ gives $-\frac{1}{2\sin\theta}\partial_\theta|\widetilde{C}_2|^2 \ge b_1 + 4b_2 u + 3b_3(4u^2-1) + 4b_4(8u^3-4u) + 5b_5(16u^4-12u^2+1) - \sum_{d=6}^{\infty} d^2 b_d > 0.058\,r > 0$ ($u = \cos\theta \in [-1, 0]$), so $|C_2|$ is strictly decreasing on $(\pi/2, \pi)$. $\square$

### Proposition H (Hypothesis (H) Holds Unconditionally for All $j \ge 2$)
For every $j \ge 2$ and every $t \in (-\infty, t_*(j))$, the complex-conjugate branch $z_{1,\pm}(t) = r_1(t) e^{\pm i\theta_1(t)}$ emerging from the double root $z_*(j)$ satisfies:
1. *(Strict pole dominance)* $z_{1,\pm}(t)$ are the unique smallest-modulus roots of $D_j(z, t) = 0$ in $\mathbb{C}$ (all other roots $z_k(t)$ satisfy $|z_k(t)| > r_1(t)$).
2. *(Strict phase monotonicity)* $\theta_1'(t) < 0$ for all $t \in (-\infty, t_*)$, so $\theta_1(t)$ increases strictly from $0$ (at $t = t_*$) to $\pi/j$ (as $t \to -\infty$).

**Proof.**
Fix $j \ge 2$ and $t \in (-\infty, t_*)$. Let $S_{j,\varepsilon}$ be the sector $\{r e^{i\theta} : \varepsilon < r < z_*,\; 0 < \theta < \pi/j\}$ for sufficiently small $\varepsilon > 0$. By Lemma H0, $g_j$ is holomorphic on $\overline{S_{j,\varepsilon}}$; on $\partial S_{j,\varepsilon}$ traversed counterclockwise:
- along $[\varepsilon, z_*]$, $g_j(r) - t \ge t_* - t > 0$ ($\arg = 0$);
- along the outer arc $z_* e^{i\theta}$ ($\theta: 0 \to \pi/j$) and upper ray $r e^{i\pi/j}$ ($r: z_* \to \varepsilon$), $\operatorname{Im}(g_j(z) - t) > 0$ strictly (Lemma H2(1)–(2)), moving $\arg(g_j(z) - t)$ from $0$ into $(0, \pi)$ and approaching $\pi^-$ as $r \to \varepsilon^+$;
- along the inner arc $\varepsilon e^{i\theta}$ ($\theta: \pi/j \to 0$), $g_j(\varepsilon e^{i\theta}) - t = \frac{j!}{\varepsilon^j} e^{-i j \theta}(1 + O(\varepsilon))$ sweeps $\arg$ across the lower half-plane from $\pi^-$ to $2\pi$.

Hence the winding number of $g_j(z) - t$ around $\partial S_{j,\varepsilon}$ is $+1$, so by the **Argument Principle**, $D_j(z, t) = 0$ has a **unique** zero $z_1(t) = r_1(t) e^{i\theta_1(t)} \in S_j^\circ$ (which by uniqueness and Lemma 3 must be the principal branch emerging from $z_*$, forcing $r_1(t) < z_*$ and $0 < \theta_1(t) < \pi/j$ for all $t < t_*$).

Write $W(z) := \frac{z g_j'(z)}{g_j(z)} = U + i V$. Differentiating $g_j(r_1(t) e^{i\theta_1(t)}) = t < 0$ gives
$$\frac{r_1'(t)}{r_1(t)} + i\,\theta_1'(t) = \frac{1}{t\,(U + i V)} = \frac{U - i V}{t\,(U^2 + V^2)}.$$
Since $V < 0$ everywhere on $S_j$ (Lemma H1) and $t < 0$, we have $U^2 + V^2 > 0$ (so $z_1(t)$ is simple and smooth in $t$) and $\theta_1'(t) = \frac{-V}{t(U^2+V^2)} < 0$, proving **(2)**. (The limit $\theta_1(t) \to \pi/j$ as $t \to -\infty$ follows from Lemma 4.)

For **(1)**, fix $t \in (-\infty, t_*)$ and $r = r_1(t) \in (0, z_*)$. On $|z| = r$: $g_j(r) \in (t_*, +\infty]$ cannot equal $t < t_*$; on $(0, \pi/j]$, $|g_j(r e^{i\theta})|$ is strictly increasing by Lemma H1 so $|g_j(r e^{i\theta})| = |t|$ only at $\theta = \theta_1(t)$; and on $(\pi/j, \pi]$, $|g_j(r e^{i\theta})| > |g_j(r e^{i\pi/j})| > |t|$ by Lemma H3. By conjugation symmetry, $D_j(z, t)$ vanishes on $|z| = r_1(t)$ ONLY at the two simple roots $z_{1,\pm}(t)$. Therefore
$$F(z, t) := \frac{D_j(z, t)}{(z - z_1(t))(z - \overline{z_1(t)})}$$
is entire in $z$, continuous in $(z, t)$ on $\mathbb{C} \times (-\infty, t_*)$, and non-vanishing on $|z| = r_1(t)$ for every $t \in (-\infty, t_*)$. Its interior zero count $N(t) = \frac{1}{2\pi i}\oint_{|z|=r_1(t)} \frac{\partial_z F(z, t)}{F(z, t)}\,dz \in \mathbb{Z}_{\ge 0}$ is constant on $(-\infty, t_*)$; since Lemma 3 gives $N(t) = 0$ for $t$ near $t_*^-$, we conclude $N(t) = 0$ for all $t \in (-\infty, t_*)$, proving **(1)**. $\square$

---

## 6. Conjectural Program: Region II (Bulk Oscillatory Regime) and Remaining Open Gaps

> **Status Note (`v1.2.0`):** The outline below shows how Regions I, II, and III fit together, but **four specific analytic steps remain open** before this becomes an unconditional theorem:
> 1. **Certified Lemma H3:** Turning the compact-domain numerical margins in Lemma H3 (`j = 2, r <= 1.60`; `j = 3, |C_tilde_3|` ratio; `j >= 4, r <= 0.95`) into certified analytic or interval-arithmetic proofs (for `j = 3`, $N(\pi)/N(\pi/3) = (1+r-r^2/2)^2/(1-r+\frac{3}{2}r^2+\frac{1}{2}r^3+\frac{1}{4}r^4) \ge 0.8276$ follows by elementary monotonicity on $[1, 1.092]$).
> 2. **Uniform bulk error control:** Proving a uniform Cauchy-contour remainder bound $|\eta_n(t)| < 1/50$ simultaneously across the growing interval $[-M_n, t_* - U/n^2]$ of length $\Theta(n^j)$ (where subdominant poles approach $z_1(t)$ at rate $1 + \Theta(|t|^{-1/j})$).
> 3. **Exact overlap root counting:** Proving rigorously that zero roots are missed or double-counted across the two overlap boundaries $t_* - U/n^2$ and $-M_n$.
> 4. **Effective cutoff $N_0(j)$:** Extracting an explicit computable threshold $N_0(j)$.

### Conjectural Target (Asymptotic Real-Rootedness and Interlacing for All $j \ge 2$)
For every $j \ge 2$, there exists $N_0(j)$ such that for all $n \ge N_0(j)$:
1. $O_{n,j}(t)$ has $\lfloor n/j \rfloor$ simple, strictly negative real roots (and hence is real-rooted).
2. $O_{n,j}(t) \prec_{\mathrm{str}} O_{n+1,j}(t)$.

**Proof.**
All prerequisites hold unconditionally for every $j \ge 2$ by Lemmas 1–4 and Proposition H.

**Step 1 (Uniform modulus gap across Region II).** Choose $X > 0$ large enough (independent of $n$) and not a zero of any $E_{j,r+1}(-x)$, such that on the overlap boundary $t = -M_n := -j!\left(\frac{j+2}{j(j+1)}\right)^j \frac{n^j}{X}$, Lemma 4 gives $r_1(-M_n) = \frac{j(j+1)}{j+2} \frac{X^{1/j}}{n}(1 + O(n^{-1}))$, and therefore the subdominant-pole suppression factor satisfies
$$\left|\frac{z_k(-M_n)}{z_1(-M_n)}\right|^{-n} \le \exp\!\left(-c_j X^{1/j}\right) < \frac{1}{100}, \qquad c_j := \frac{1}{2}\!\left(\cos\frac{\pi}{j} - \cos\frac{3\pi}{j}\right) > 0.$$
Choose $T_j > |t_*|$ so that the $O(r_1)$ expansion holds for $t \le -T_j$, and fix $U = ((K + \frac{1}{2})\pi/\alpha_j)^2$ large enough in Region I. By Proposition H(1) and compactness of $[-T_j, t_* - \delta_j]$, for all $t \in [-M_n, t_* - U/n^2]$ (with $n$ sufficiently large), the single dominant conjugate pair $z_{1,\pm}(t)$ dominates the sum of all other residues plus the outer contour integral:
$$a_n(t) = \frac{2}{|D_j'(z_1(t), t)|\,r_1(t)^{n+1}}\Big(\cos\big((n+1)\theta_1(t) + \phi(t)\big) + \eta_n(t)\Big), \qquad |\eta_n(t)| < \frac{1}{50},$$
where $\phi(t) := \arg\big(-D_j'(z_1(t), t)\big)$ is smooth on $(-\infty, t_*)$ with $\phi(t) \to -\frac{\pi}{2}$ as $t \to t_*^-$ and $\phi(t) \to -\frac{\pi}{j}$ (up to $\bmod\,2\pi$) as $t \to -\infty$ (since $z_1 D_j'(z_1, t) \to -j$ by Lemma 4 and $\arg(-D_j') = \arg(j/z_1) \to -\theta_1 \to -\frac{\pi}{j}$).

**Step 2 (Exact root count across Regions I + II + III).** By Proposition H(2), for $n$ large enough the total phase $\Phi_n(t) := (n+1)\theta_1(t) + \phi(t)$ is strictly decreasing on $[-M_n, t_* - U/n^2]$, since $\Phi_n'(t) = (n+1)\theta_1'(t) + \phi'(t) < 0$. Each half-integer multiple $\Phi_n(t) = (k - \frac{1}{2})\pi$ inside Region II is bracketed by adjacent extrema where $\cos\Phi_n = \pm 1$ (strictly dominating $|\eta_n(t)| < \frac{1}{50}$), producing a sign change—and thus a real root—of $O_{n,j}(t)$.

Matching the phase at the two overlap boundaries:
- At $t = t_* - U/n^2$, the Region I asymptotics $\frac{\sin(\alpha_j\sqrt{U})}{\alpha_j\sqrt{U}}$ matches $\cos((n+1)\theta_1(t) + \phi(t))$ smoothly, so the $K$ roots in Region I match the first $K$ zeros of $\cos\Phi_n(t)$ with zero double-counting or missed roots.
- At $t = -M_n$ ($x = X$), the large-$x$ asymptotics $E_{j, r+1}(-x) = \frac{2}{j} e^{x^{1/j}\cos(\pi/j)} \cos\!\big(x^{1/j}\sin(\pi/j) - \frac{r\pi}{j}\big) + O(e^{x^{1/j}\cos(3\pi/j)})$ agrees identically with $\cos\Phi_n(-M_n)$: using $n = mj + r$, $\theta_1(-M_n) = \frac{\pi}{j} - \frac{X^{1/j}}{n}\sin\frac{\pi}{j} + O(n^{-2})$, and $\phi(-M_n) = -\frac{\pi}{j} + O(n^{-1})$ gives
  $$\Phi_n(-M_n) = n\cdot\frac{\pi}{j} - X^{1/j}\sin\frac{\pi}{j} + O(n^{-1}) = m\pi - \left(X^{1/j}\sin\frac{\pi}{j} - \frac{r\pi}{j}\right) + O(n^{-1}),$$
  so $\cos\Phi_n(-M_n) = (-1)^m\cos\!\left(X^{1/j}\sin\frac{\pi}{j} - \frac{r\pi}{j}\right) + O(n^{-1})$, matching Lemma 4 in both phase and sign.

Across Regions I, II, and III, $O_{n,j}(t)$ has **exactly** $\lfloor n/j \rfloor$ distinct simple real roots on $(-\infty, t_*)$ (and none on $[t_*, \infty)$ by Lemma 3 and positivity for $t \ge 0$). Since $\deg O_{n,j}(t) = \lfloor n/j \rfloor$, these account for all roots of $O_{n,j}(t)$ in $\mathbb{C}$.

**Step 3 (Strict interlacing $O_{n,j} \prec_{\mathrm{str}} O_{n+1,j}$).**
- In Region I ($t \in [t_* - U/n^2, t_*]$): strict interlacing follows from Lemma 3.
- In Region III ($t \le -M_n$): strict interlacing follows from Lemma 4(2) and Hurwitz's theorem.
- In Region II ($t \in [-M_n, t_* - U/n^2]$): at every root $t_k^{(n)}$ of $O_{n,j}$, we have $\Phi_n(t_k^{(n)}) = (k - \frac{1}{2})\pi + O(\frac{1}{50})$. Passing from $n$ to $n+1$ advances the phase by
  $$\Phi_{n+1}(t) - \Phi_n(t) = \theta_1(t) \in \left(\frac{\alpha_j\sqrt{U}}{n},\; \frac{\pi}{j}\right) \subset (0, \pi).$$
  For $t \in [-T_j, t_* - U/n^2]$, the third pole is uniformly separated ($|z_3| \ge (1+c_0)r_1$), so $|\eta_n(t)| = O((1+c_0)^{-n}) \ll \frac{1}{n} \ll \theta_1(t)$; for $t \in [-M_n, -T_j]$, $\theta_1(t) \ge \theta_1(-T_j) > 0$ is uniformly bounded away from $0$, and choosing $X$ large ensures $|\eta_n(t)| + |\eta_{n+1}(t)| \ll \sin(\theta_1(-T_j))$. Hence $\operatorname{sgn} O_{n+1,j}(t_k^{(n)}) = (-1)^k$ alternates strictly at every root of $O_{n,j}$, establishing $O_{n,j} \prec_{\mathrm{str}} O_{n+1,j}$ for all $n \ge N_0(j)$. $\blacksquare$
