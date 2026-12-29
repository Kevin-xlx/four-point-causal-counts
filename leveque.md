# A sharp bound for box discrepancy in terms of diaphony

How large can the error on a single box be when a measure has small weighted Fourier coefficients in aggregate? In every fixed dimension, the optimal power of the diaphony is $2/3$. The dimension enters the power of a logarithm. A family of smooth densities bounded between $1/2$ and $3/2$ shows why the logarithm is necessary.

## Definitions and result

Fix an integer $s\ge 1$. Identify the torus with $[0,1)^s$, write $\lambda$ for Lebesgue probability measure and let $\mu$ be any Borel probability measure. Its extreme discrepancy is

$$
D(\mu)=\sup_B |\mu(B)-\lambda(B)|,
\qquad B=\prod_{i=1}^s [a_i,b_i),\qquad 0\le a_i<b_i\le 1.
$$

The star discrepancy $D^*(\mu)$ restricts the supremum to boxes with all $a_i=0$. Inclusion-exclusion gives $D^*\le D\le 2^s D^*$. Our normalization of the trigonometric diaphony is

$$
F(\mu)^2=\sum_{h\in\mathbb Z^s\setminus\{0\}}
  \frac{|\widehat\mu(h)|^2}{r(h)^2},\qquad
r(h)=\prod_{i=1}^s\max(1,|h_i|),\qquad
\widehat\mu(h)=\int e^{-2\pi i h\cdot x}\,d\mu(x).
$$

The weights $r(h)^{-2}$ are summable. For $N$ points $x_1,\ldots,x_N$ use $\mu=N^{-1}\sum_{k=1}^N\delta_{x_k}$, so the Fourier coefficients are averages and the count in a box is divided by $N$. All implicit constants below depend only on $s$. Logarithms are natural unless a base is displayed.

**Theorem.** For $0<D=D(\mu)\le 1$,

$$
F(\mu)^2\ \gtrsim_s\ \frac{D^3}{\log^{2s-2}(e/D)}. \tag{1}
$$

At $D=0$ the right side is defined by continuity. Equivalently, as $F\downarrow0$,

$$
D(\mu)\ \lesssim_s\ F^{2/3}\log^{(2s-2)/3}(e/F). \tag{2}
$$

The orders in (1) and (2) are sharp for both $D$ and $D^*$. For every sufficiently small $\delta>0$ there is a smooth density between $1/2$ and $3/2$ with $D^*=D=\delta$ attaining (1) up to a dimension-dependent factor. All its proper coordinate projections are uniform. Equal-weight finite point sets also attain the order along a sequence with discrepancy tending to zero.

To see the equivalence for small $F$, first take $D\ge F$ in (1), so $\log(e/D)\le\log(e/F)$. When $D<F$ the bound (2) follows directly. Conversely, (2) implies $D\lesssim_s F^{1/2}$ for small $F$, so $\log(e/F)\lesssim_s\log(e/D)$. Cubing (2) then gives (1), and values of $F$ bounded away from zero are harmless since $D\le1$.

## Proof of the bound

### 1. Test against smooth functions

For a smooth periodic function $g$ and $A\subseteq\{1,\ldots,s\}$, write $\partial_A$ for differentiation once in each coordinate in $A$, with $\partial_\varnothing g=g$. Fourier expansion, Cauchy–Schwarz and Parseval give

$$
\begin{aligned}
\left|\int g\,d(\mu-\lambda)\right|
&\le F(\mu)\left(\sum_h r(h)^2 |\widehat g(h)|^2\right)^{1/2} \\
&\le F(\mu)\left(\sum_A\|\partial_Ag\|_2^2\right)^{1/2}.
\end{aligned} \tag{3}
$$

Indeed $r(h)^2\le\prod_i(1+4\pi^2 h_i^2)$, whose expansion gives the last sum. Smoothness ensures absolute convergence even when $\mu$ has atoms.

### 2. Approximate a box from inside

Choose a smooth nondecreasing function $\theta$ with values in $[0,1]$, equal to zero on $(-\infty,1]$ and one on $[2,\infty)$. For an interval $I=[a,b)$ set

$$
f_j(x)=\theta(2^j(x-a))\,\theta(2^j(b-x)),\qquad
d_j=f_j-f_{j-1},\qquad j\ge 1.
$$

Here $f_0=0$ on $[0,1]$. The functions extend smoothly by periodicity because each vanishes near the endpoints of the unit interval. The $d_j$ are nonnegative and sum to the indicator of $(a,b)$. Both $d_j$ and $d'_j$ are supported where

$$
2^{-j}\le\min(x-a,b-x)\le 4\cdot 2^{-j}.
$$

Thus each point lies in at most three of these supports. The support length is $O(2^{-j})$ and $\|d'_j\|_\infty=O(2^j)$, uniformly in $I$. In particular,

$$
\int d_j\lesssim 2^{-j},\qquad
\|d_j\|_2^2\lesssim 2^{-j},\qquad
\|d'_j\|_2^2\lesssim 2^j.
$$

For the intervals $I_i$ of $B$, use these functions $d_{i,j}$ and form the finite sum

$$
g_L(x)=\sum_{\substack{j_i\ge 1\\|j|\le L}}\prod_{i=1}^s d_{i,j_i}(x_i),
\qquad |j|=j_1+\cdots+j_s,\qquad L\ge s.
$$

It satisfies $0\le g_L\le\mathbf 1_B$ everywhere, including the faces. The full sum equals $\mathbf 1_B$ Lebesgue almost everywhere. There are $\binom{m-1}{s-1}$ positive multi-indices of sum $m$, so

$$
\lambda(B)-\int g_L\,d\lambda
\lesssim_s\sum_{m>L}m^{s-1}2^{-m}\lesssim_s L^{s-1}2^{-L}. \tag{4}
$$

Every mixed derivative of a product in $g_L$ has squared $L^2$ norm at most $C_s2^{|j|}$ by the one-dimensional bounds. For each derivative at most $3^s$ products contribute at any given point. Squaring the sum therefore costs at most $3^s$ times the sum of squares. Hence

$$
\sum_A\|\partial_Ag_L\|_2^2\lesssim_s
\sum_{m=s}^L m^{s-1}2^m\lesssim_s L^{s-1}2^L. \tag{5}
$$

### 3. Control both signs and choose the scale

Since $\mu$ is positive, $\mu(B)\ge\int g_L\,d\mu$. Equations (3)–(5) bound the deficit $\lambda(B)-\mu(B)$. A surplus in $B$ equals the deficit in its complement. Partition the complement by the first coordinate outside its interval and the side of that interval on which it lies. This gives at most $2s$ disjoint half-open boxes, and the same bound applies to each. Thus, for a constant $C_s\ge 1$ and every integer $L\ge s$,

$$
D\le C_s\left(L^{s-1}2^{-L}+F L^{(s-1)/2}2^{L/2}\right). \tag{6}
$$

Choose the least $L\ge s$ for which $C_s L^{s-1}2^{-L}\le D/2$. Such an $L$ is $O_s(\log(e/D))$ since $L^{s-1}2^{-L/2}$ is bounded in terms of $s$. Failure at the preceding integer gives $2^L\lesssim_s L^{s-1}/D$, which also holds for $L=s$. Substitution in (6) yields

$$
D/2\lesssim_s F L^{s-1}/\sqrt D.
$$

This proves (1). In particular the argument never requires $\mu$ to give zero mass to the boundary of a box.

## Sharpness for smooth positive densities

Take a fixed smooth function $0\le\psi\le1$ compactly supported in $(1/2,1)$ with $a=\int\psi>0$. Put $c=1/2$ and define

$$
u_j(x)=\psi(2^j(c-x))-\psi(2^j(x-c)),\qquad
U_j(x)=\int_0^x u_j(t)\,dt,\qquad j\ge1.
$$

Each $u_j$ has integral zero and the supports for distinct $j$ are disjoint. Each primitive $U_j$ vanishes outside $[c-2^{-j},c+2^{-j}]$, lies between zero and $a2^{-j}$, and takes its maximum at $c$. Both functions are smooth and periodic.

For $L\ge s$ let $J_L$ be the positive multi-indices of sum $L$ and put $M_L=|J_L|=\binom{L-1}{s-1}$. Define $\mu_L$ by its density

$$
\rho_L(x)=1+\frac12\sum_{j\in J_L}\prod_{i=1}^s u_{j_i}(x_i).
$$

The product supports are disjoint, so $1/2\le\rho_L\le3/2$. Integrating out any coordinate leaves the constant density one. The integral of $u_j$ over any interval has absolute value at most $a2^{-j}$, attained with positive sign on $[0,c)$. As a result the same box $[0,c)^s$ maximizes all the product integrals at once, giving

$$
D^*(\mu_L)=D(\mu_L)=\frac{a^s}{2}M_L2^{-L}=:\delta_L. \tag{7}
$$

Define $H_L=\frac12\sum_{j\in J_L}\prod_i U_{j_i}$. Its full mixed derivative is $\rho_L-1$. The nonconstant Fourier coefficients of $\rho_L$ vanish if any frequency coordinate is zero. For all remaining frequencies the factors from differentiation cancel $r(h)$, so

$$
F(\mu_L)^2=(2\pi)^{2s}\sum_{h_1\cdots h_s\ne0}|\widehat H_L(h)|^2
\le(2\pi)^{2s}\|H_L\|_2^2.
$$

The primitives need not have disjoint supports. In one coordinate,

$$
\int U_j U_k\le 2a^2\,2^{-j-k-\max(j,k)}.
$$

For $j,k\in J_L$, the identity $\sum_i\max(j_i,k_i)=L+\|j-k\|_1/2$ now gives

$$
\|H_L\|_2^2\lesssim_s
2^{-3L}\sum_{j,k\in J_L}2^{-\|j-k\|_1/2}
\lesssim_s M_L2^{-3L},
$$

because the sum of $2^{-\|v\|_1/2}$ over $v\in\mathbb Z^s$ is finite. Since $M_L\asymp_s L^{s-1}$ and $\log(e/\delta_L)\asymp_s L$ as $L\to\infty$, we obtain

$$
F(\mu_L)^2\lesssim_s \frac{\delta_L^3}{\log^{2s-2}(e/\delta_L)}.
$$

Together with (1), this also gives $\log(e/F(\mu_L))\asymp_s L$, proving sharpness in (2). For all large $L$, $\delta_{L+1}/\delta_L=L/(2(L-s+1))$ lies in $[1/2,1)$. For $\delta_{L+1}<\delta\le\delta_L$ mix $\mu_L$ with $\lambda$ using weight $\delta/\delta_L$ on $\mu_L$. Both $F$ and the discrepancies scale by that weight, proving the claim at every sufficiently small $\delta$.

## Equal-weight point sets

Fix $L$ and partition $[0,1)^s$ into $m^s$ congruent half-open cubes. Take $N=m^{2s}$ and choose integer counts in the cubes by rounding $N\mu_L(Q)$ down and adding one in as many distinct cubes as needed to reach $N$. Place that many distinct points in the interior of each cube. The empirical probability $\nu_m$ differs from $\mu_L$ by at most $m^s/N$ on any union of cubes.

Every box lies between inner and outer unions of cubes whose difference lies in strips of width at most $2/m$ about its faces. The bounded density gives

$$
\sup_B |\nu_m(B)-\mu_L(B)|\lesssim_s m^{-1}+m^s/N\longrightarrow0.
$$

Both discrepancies therefore converge. For fixed $h$, uniform continuity of the Fourier character on cubes and the same rounding bound give $\widehat\nu_m(h)\to\widehat\mu_L(h)$. Dominated convergence with weights $r(h)^{-2}$ gives $F(\nu_m)^2\to F(\mu_L)^2$. For each successive $L$ choose $m$ large enough to keep both discrepancies within a factor of two of $\delta_L$ and $F^2$ within a factor of two of $F(\mu_L)^2$. This yields the asserted sequence of finite sets. The argument concerns a uniform inequality across all cardinalities. It gives no optimal size for a set realizing a prescribed discrepancy.

## Sharp comparison with average box errors

The same argument gives a family of bounds that includes $p=1$. Write $\sigma=\mu-\lambda$, $A(x)=\sigma(\prod_i[0,x_i))$, and fix $1\le p<\infty$. Consider the following three normalized errors.

- The star $L^p$ discrepancy is $S_p=\|A\|_p$.
- The extreme $L^p$ discrepancy is $E_p=(\int_{a_i<b_i\ \forall i}|\sigma(\prod_i[a_i,b_i))|^p\,da\,db)^{1/p}$.
- The periodic $L^p$ discrepancy $T_p$ uses all pairs $a,b\in[0,1)^s$ in the same integral, interpreting each interval as the positively oriented arc from $a_i$ to $b_i$ on the circle. Equal endpoints have measure zero in the integral.

For each $W_p\in\{S_p,E_p,T_p\}$ we have the sharp bound

$$
W_p^p\ \gtrsim_{s,p}\ \frac{D^{p+1}}{\log^{p(s-1)}(e/D)}. \tag{8}
$$

In fact the bound holds even for the distance $R_p$ from $A$ in $L^p$ to the space of sums $\sum_i v_i(x_1,\ldots,x_{i-1},x_{i+1},\ldots,x_s)$, where $v_i\in L^p$ omits coordinate $i$.

**Comparison of the errors.** Let $P_i$ denote averaging in coordinate $i$ and put $P=\prod_i(1-P_i)$. Since $A-PA$ is a sum of functions each missing a coordinate, $R_p\le\|PA\|_p$ and clearly $R_p\le S_p$. For fixed $x,y$, take the alternating difference of $A$ obtained by choosing $x_i$ or $y_i$ in each coordinate, with sign $(-1)^k$ for $k$ choices of $y_i$. Inclusion-exclusion identifies its absolute value with the absolute error on the box between the two points, using the smaller endpoint first in each coordinate. Averaging the signed difference in $y$ yields $PA(x)$. Jensen's inequality and the $2^s$ choices of endpoint order give

$$
R_p^p\le\|PA\|_p^p\le 2^s E_p^p\le 2^s T_p^p.
$$

**Lower bound.** The minorant $g_L$ above vanishes near every face of the cube. Integrating the full mixed derivative $\partial_{[s]}g_L$ over $x_i>t_i$ for every $i$ and using Fubini gives

$$
\int g_L\,d\sigma=(-1)^s\int A(x)\,\partial_{[s]}g_L(x)\,dx.
$$

The right side is unchanged if we subtract from $A$ any sum of the indicated functions missing a coordinate. Hölder's inequality thus bounds the left side in absolute value by $R_p\|\partial_{[s]}g_L\|_q$, where $1/p+1/q=1$.

For $1<p<\infty$, each differentiated product on level $m=|j|$ has support of measure $O_s(2^{-m})$ and supremum $O_s(2^m)$. Bounded overlap gives

$$
\|\partial_{[s]}g_L\|_q^q
\lesssim_{s,p}\sum_{m=s}^L m^{s-1}2^{(q-1)m}
\lesssim_{s,p} L^{s-1}2^{(q-1)L}.
$$

For $p=1$, at most $3^s$ terms contribute at any point, so $\|\partial_{[s]}g_L\|_\infty\lesssim_s 2^L$. Both estimates read $\|\partial_{[s]}g_L\|_q\lesssim_{s,p} L^{(s-1)/q}2^{L/p}$. The deficit and complement argument used in (6) gives

$$
D\lesssim_{s,p} L^{s-1}2^{-L}+R_p L^{(s-1)/q}2^{L/p}.
$$

Choosing the least scale that makes the first term including its constant at most $D/2$ gives $2^L\lesssim_{s,p} L^{s-1}/D$ and $L\lesssim_{s,p}\log(e/D)$. Consequently $D^{1+1/p}\lesssim_{s,p} R_p L^{s-1}$, proving (8).

**Sharpness.** For the smooth examples $\mu_L$, the anchored discrepancy function is $A=H_L$. Away from the null set where any $x_i=c$, choose integers $k_i\ge1$ with $2^{-k_i-1}<|x_i-c|\le2^{-k_i}$. A term of $H_L$ can contribute only if $j_i\le k_i$ for every $i$. For $m=\sum_i k_i\ge L$ there are at most $\binom{m-L+s-1}{s-1}$ such terms, by counting the nonnegative differences $k_i-j_i$. Each term has size $O_s(2^{-L})$. The region for a fixed $k$ has volume at most $2^{-m}$, and no term contributes when $m<L$. Thus

$$
\begin{aligned}
S_p^p&\lesssim_{s,p}
2^{-pL}\sum_{m\ge L}m^{s-1}(1+m-L)^{p(s-1)}2^{-m} \\
&\lesssim_{s,p} L^{s-1}2^{-(p+1)L}.
\end{aligned}
$$

This is the order claimed in (8) by (7). The same alternating difference, now estimated by the triangle inequality in $L^p(dx\,dy)$, gives $2^{s/p}E_p\le 2^s S_p$. For the smooth examples, every proper projection of $\sigma$ vanishes. Replacing a wrapping interval by the ordinary interval between its endpoints therefore reverses the sign of the error. It follows that $T_p^p=2^sE_p^p$ for these examples. This proves the matching upper estimates for all four quantities. Mixtures with $\lambda$ handle intermediate discrepancies as before. The finite sets obtained by cube rounding also approximate these errors, since a periodic box is a disjoint union of at most $2^s$ ordinary boxes and distance to a fixed subspace is Lipschitz in $L^p$.

For related comparisons and results on the minimum errors for a fixed number of points, see [Hinrichs, Kritzinger and Pillichshammer (2021)](https://doi.org/10.4064/aa200520-22-12) and [Kritzinger and Pillichshammer (2022)](https://doi.org/10.4064/aa210913-14-6). Equation (8) controls a worst box through an average for the same probability measure. Its $p=1$ case makes no assertion about the optimal $L^1$ discrepancy as a function of cardinality.

## Historical comparison and scope

H. Stegbuchner's [multidimensional LeVeque inequality](https://doi.org/10.1007/BF01305914) (*Monatshefte für Mathematik* **87**, 1979, 167–169) gives $D\lesssim_s(F^2)^{1/(s+2)}$ for finite point sets. The statement and normalization can be checked in [Tamagawa, pp. 99–100](https://library.slmath.org/books/Book41/files/tamagawa.pdf#page=54) and [Strauch and Porubský, Theorem 1.11.2.3](https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf#page=97). Equation (2) recovers the classical power in one dimension and improves this particular estimate for every fixed $s\ge2$ as $F\to0$.

Here sharpness concerns the powers of $F$ and the logarithm. The optimal constants and their dependence on dimension are separate questions. A limited search on multidimensional LeVeque inequalities, diaphony, box discrepancy, and hyperbolic cross estimates did not establish priority. The argument is a research draft and awaits independent review.
