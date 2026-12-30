# One extra bit and a sharp discrepancy bound

Let $N_j$ count comparable pairs among the first $j$ independent points. The main statistic here is

$$
B=\Pr(N_4=3,\ N_3\in\{0,3\}).
$$

The samples are nested. We only need to ask whether the first three points are a chain or an antichain when the four-point count is exactly balanced.

**Theorem.** Suppose the four-point count has its flat distribution. Then $B\ge 1/24$, with equality exactly at the uniform permuton. In particular, the conditional probability of a chain or antichain on the first three points given $N_4=3$ is at least $1/6$, with the same equality case.

Let $d$ be the largest absolute difference between the measure of an axis-parallel rectangle and its area. There is an absolute $c>0$ such that for $d>0$,

$$
B-\frac1{24}\ \ge\ c\,\frac{d^3}{\log^2(e/d)}.
$$

For every sufficiently small prescribed $d>0$ there is a smooth density between $1/4$ and $2$ with exactly that discrepancy, flat count laws **simultaneously at every size from two through nine**, and

$$
B-\frac1{24}\ \le\ C_0\,\frac{d^3}{\log^2(e/d)}
$$

for an absolute $C_0$. The argument below proves sharpness through eight using [the eight-point construction](simultaneous.md). The [extension through nine](sharp-nine.md) handles the additional quartic condition using the [nine-point certificate](nine-point.md).

The lower bound under the four-point hypothesis applies to every permuton, meaning a probability measure $\mu$ on the unit square with both marginals uniform, including singular measures. Independent increasing transformations to uniform marginals preserve every count for continuous marginals. In the smooth positive metric setting, the uniform permuton means the original density factors into a function of each coordinate, exactly the flat case in the [four-point note](four-point.md).

## From a nested count to a known forcing event

Write $H_{ij}=+1$ for a comparable pair and $-1$ otherwise. Define

$$
X=H_{12}H_{34},\qquad Y=H_{13}H_{24},\qquad Z=H_{14}H_{23},
\qquad F=\Pr(X=Y=Z).
$$

In the rank notation of the four-point note, the event consists of

$$
1234,\ 1432,\ 2143,\ 2341,\ 3214,\ 3412,\ 4123,\ 4321.
$$

Indeed, in increasing first-coordinate order, these are the cyclic shifts of the increasing and decreasing second-coordinate orders. One can check the list by comparing the three opposite-edge products for each of the 24 permutations. [Chan, Král’, Noel, Pehova, Sharifzadeh and Volec, Theorem 7](https://arxiv.org/abs/1909.11027) prove $F\ge 1/3$ with equality exactly at uniformity. We give a direct quantitative proof below.

For signs $X,Y,Z$ one has the pointwise identity

$$
4\mathbf 1_{X=Y=Z}=XYZ+X+Y+Z+8\mathbf 1_{X=Y=Z=-1}.
$$

All three signs are negative exactly when the three comparable edges form a star or a triangle. In each case exactly one of the four triples is monochromatic, and conversely a monochromatic triple with three edges in total gives one of these two graphs. Exchangeability therefore gives $\Pr(X=Y=Z=-1)=4B$. Also $XYZ=(-1)^{N_4}$ and the edges of a matching are independent. With $\tau=\mathbb E H_{12}=\mathbb E N_4/3-1$ this proves

$$
F=8B+\tfrac14\mathbb E(-1)^{N_4}+\tfrac34\tau^2.
$$

Thus the flat mean and parity alone imply $F=8B$. The full flat law additionally gives $\Pr(N_4=3)=1/4$. On the [four-point branch](four-point.md) this identity yields $B=1/24+t^2/13860+O(t^4)$.

## A sum of squares on the torus

Identify opposite edges of the square. Let $D$ be the double-centered version of $C(x,y)-xy$, where $C$ is the joint distribution function. Double centering subtracts the two one-variable averages and adds the overall average. Thus $D$ is continuous and periodic with mean zero on each horizontal and vertical line. Its mixed derivative is $\mu-dx\,dy$ in the sense of distributions. In particular, the rectangular increment of $D$ equals the signed discrepancy (mass minus area) of that rectangle, also for intervals wrapping around the torus.

For independent $P=(x,y)$ and $Q=(s,t)$ with law $\mu$ put

$$
R=\int D^2\,dx\,dy,\qquad W=\int D^2\,d\mu,\qquad
A=D(x,y)+D(s,t)-D(x,t)-D(s,y).
$$

We claim the exact identity

$$
\boxed{\displaystyle F-\frac13=72R+24W+12\mathbb E A^2.}
$$

First take a smooth periodic density $\rho=1+D_{xy}$. Write $z(a)=1-2\{a\}$ with $\{a\}$ the fractional part and $L=z(s-x)z(t-y)$. For fixed $P,Q$, the expectation of $H(P,U)H(Q,U)$ over a fresh point $U$ is the expectation of the product of two signs, each negative exactly inside the interval between the respective coordinates. Replacing either interval by its complement just reverses the corresponding sign. Using the positively oriented intervals from $x$ to $s$ and from $y$ to $t$ gives $L+4A$ up to sign, by uniform marginals and the rectangle increment formula. Conditioning on opposite vertices of a four-cycle and using independence of the other two therefore gives

$$
\mathbb E[XY]=\mathbb E[(L+4A)^2],\qquad
F=\tfrac14(1+3\mathbb E[XY]).
$$

The second equality follows by exchangeability and $4\mathbf 1_{X=Y=Z}=1+XY+YZ+ZX$.

To calculate $\mathbb E L^2$, the constant-density term is $1/9$ and both terms linear in $D_{xy}$ vanish. The continuous periodic function $z^2$ has second derivative $8(1-\delta_0)$, where $\delta_0$ is the unit point mass. Integrating by parts in all four variables in the remaining term gives

$$
\mathbb E L^2-\frac19
=64\int D(x,y)D(s,t)(\delta_{x=s}-1)(\delta_{y=t}-1)\,dx\,dy\,ds\,dt
=64R
$$

by the zero line means. Here the delta factors identify the indicated integration variables. For the cross term, one integration in each coordinate using $z'=2\delta_0-2$ gives

$$
\int z(s-x)z(t-y)\rho(s,t)\,ds\,dt=4D(x,y).
$$

Consequently $\mathbb E[L D(x,y)]=4W$. For the off-diagonal corner the two integrals separate at fixed $x,t$. They are $\int z(s-x)\rho(s,t)\,ds=-2D_y(x,t)$ and $\int z(t-y)\rho(x,y)\,dy=2D_x(x,t)$. Hence

$$
\mathbb E[L D(x,t)]
=-4\int D D_xD_y\,dx\,dy
=2\int D^2 D_{xy}\,dx\,dy=2(W-R).
$$

Swapping $P,Q$ gives the other two terms, so $\mathbb E[LA]=4(W+R)$. Expansion proves the claimed identity.

For a general permuton, convolve on the torus with a smooth approximate identity. The marginals stay uniform and the corresponding centered primitives converge uniformly to $D$, since they are the convolutions of $D$ itself. This gives convergence of all three terms on the right by weak convergence of the measures and their products. Pattern probabilities also converge, since coordinate ties and boundary points have probability zero. The identity follows in full generality. It proves the equality case directly, since $R=0$ forces $D=0$ everywhere.

## Controlling the largest rectangle discrepancy

Let $\delta=\|D\|_\infty$, so $d\le 4\delta$. The integral formulas above yield $\delta\le1/4$ and a Lipschitz constant $1/2$ in each coordinate by uniform marginals, first for smooth densities and then by approximation.

We may assume $D(p)=\delta>0$ at a point $p$. If the largest absolute value occurs with negative sign, reflect the second coordinate. The new primitive is $-D(x,1-y)$ and both $R$ and $d$ are unchanged.

Let $T_r$ average over a forward horizontal interval of length $r$ starting at a point, and let $U_s$ average over a backward vertical interval of length $s$. For an integer $m\ge1$ put $h=2^{-m}$, $r_j=2^{-j}$, $s_j=h/r_j$ and $\Delta_j=T_{r_j}-T_{2r_j}$. Since $T_1D=0$, telescoping and the Lipschitz bound give

$$
\delta\le h/4+\sum_{j=1}^m\Delta_jD(p).
$$

The nonnegativity of $\mu$ gives a one-sided estimate at every scale,

$$
\Delta_j(D-U_{s_j}D)(p)\le r_js_j/4=h/4.
$$

Indeed, $\Delta_j$ is half the difference of the averages over two adjacent intervals of length $r_j$. Pair each location in the first interval with its translate by $r_j$ in the second. The difference of their vertical increments over height $b$ is minus the signed discrepancy of a rectangle of width $r_j$ and height $b$, hence at most $r_j b$. Average over $0\le b\le s_j$ and multiply by $1/2$.

The integration kernels of $\Delta_j U_{s_j}$ at $p$ are orthogonal in $L^2$ of area. Their horizontal factors are Haar functions on nested intervals, each smaller support lying in a constant half of each larger one. Each product kernel has squared norm $1/(2r_js_j)=1/(2h)$. Cauchy–Schwarz now gives

$$
\delta\le (m+1)h/4+\sqrt{mR/(2h)}.
$$

Choose the least $m\ge1$ with $(m+1)2^{-m}\le2\delta$. Then $h>\delta/m$, $m=O(\log(e/\delta))$ and $R\ge h\delta^2/(2m)>\delta^3/(2m^2)$. Since $\delta\ge d/4$, the stated lower bound follows from $8(B-1/24)\ge72R$ under flat mean and parity.

## Why the logarithm and the exponent are sharp

We first build localized perturbations whose centered primitives have a large rectangular increment relative to their squared integral. We then correct their count probabilities without changing the order of those two quantities. Constants implicit in $O$ and $\asymp$ below are independent of $m$. Here $a_m\asymp b_m$ means that their ratio is bounded above and below by positive constants.

### A family of smooth perturbations

Take an even smooth cutoff $\chi$ supported in $(-1,1)$ and equal to one on $[-1/2,1/2]$. Fix a sufficiently large even integer $K$, specified below. Let

$$
g(v)=\frac{d^{K}}{dv^{K}}\left(\frac{v^{K}\chi(v)}{K!}\right).
$$

Then $g$ is even, is one on the central half, and has zero moments of degrees zero through $K-1$ by integration by parts. In particular each translated and rescaled copy of $g'$ annihilates all polynomials of degree at most $K$.

For $j=1,\ldots,m$ put

$$
r_j=2^{-j-2},\qquad s_j=2^{j-m-2},\qquad h=r_js_j=2^{-m-4}.
$$

Define

$$
\begin{aligned}
\Phi_r(x)&=g((x-1/4)/r)-g((x-3/4)/r),\\
\Psi_s(y)&=g((y-1/2)/s),\\
D_m(x,y)&=\varepsilon h\sum_{j=1}^m\Phi_{r_j}(x)\Psi_{s_j}(y),
\qquad f_m=\partial_x\partial_y D_m.
\end{aligned}
$$

Choose $\varepsilon>0$ fixed with $\varepsilon\|g'\|_\infty^2\le1/2$. The horizontal derivative supports at different scales are disjoint, as each derivative is confined to the two shoulders of a bump. Hence $|f_m|\le1/2$. The perturbation has zero marginals, is even under $x\mapsto1-x$ and odd under $y\mapsto1-y$. Also $\|f_m\|_1=O(mh)$ by scaling.

The primitive $D_m$ already has zero line means. Terms at different scales are orthogonal because the larger horizontal bump is constant over the smaller bump, whose integral vanishes. Thus

$$
R_m=\int D_m^2\,dx\,dy
=2\varepsilon^2 m h^3\left(\int_{-1}^1 g^2\right)^2.
$$

The rectangle from $(0,0)$ to $(1/4,1/2)$ has discrepancy $\varepsilon mh$ for density $1+f_m$. Conversely all rectangular increments are $O(mh)$ by the sup norm of $D_m$.

### Transferring a regular zero to the localized examples

Here are the precise hypotheses needed from [the simultaneous construction](simultaneous.md). Stating them separately makes the argument independent of the choice of polynomial modes and the number of samples.

1. In the class of densities $1+w$ symmetric under $x\mapsto1-x$ with uniform marginals, finitely many equations $P_i(w)=0$ suffice to give the desired flat count laws, including the four-point law. Each $P_i$ is a fixed linear combination of differences from flat count probabilities, up to a fixed maximum sample size $N$.
2. There is a polynomial perturbation $w(t,a)=tU_a+t^2 V_a$ with this symmetry and zero marginals, with coefficients smooth in a vector $a$ of as many real variables as equations. For integers $q_i\in\{2,3\}$ the functions $t^{-q_i}P_i(w(t,a))$ extend smoothly to $t=0$. At zero their vector $G(a)$ has a root $a_0$ with invertible derivative.
3. In each row with $q_i=3$ the quadratic term of $P_i$ vanishes on perturbations even in the first coordinate and odd in the second. It suffices to check this for smooth perturbations with zero marginals.

Here $N=8$. With $p_{n,k}$ the probability of $k$ inversions on $n$ points, the 23 rows with $q_i=2$ impose the flat probabilities for $0\le k\le k_n$, where $(k_3,k_4,k_5,k_6,k_7,k_8)=(0,0,2,3,5,7)$. The two rows with $q_i=3$ impose the flat differences

$$
\sum_{k\equiv0\pmod3} p_{n,k}-\sum_{k\equiv2\pmod3} p_{n,k},
\qquad n\in\{7,8\}.
$$

For clarity, the quadratic cancellation in these last two rows can also be checked independently of the polynomial family. Fix the two marked positions in the ordered-simplex expansion and their two distinct image ranks. The integral of the two perturbation factors is the same for every permutation with those images. For each such choice, the numbers of permutations with inversion count congruent to zero and to two modulo three are equal. The exhaustive check in [verify_sharp.py](../scripts/verify_sharp.py) counts these completions for all $882+1568$ choices. Thus the entire quadratic term vanishes for arbitrary smooth perturbations.

Let $L$ bound the polynomial degree of $U_a,V_a$ in either coordinate. Take $K\ge N(L+1)$, for instance $K=88$ since $L\le10$ in the simultaneous construction. We will prove that for a sufficiently large fixed $M$, all large $m$, and every $0\le u\le1$, the corrected density

$$
\rho_{m,u}=1+u f_m+w(t,a),\qquad t=M\sqrt{R_m}
$$

solves every equation for some $a$ in a fixed bounded neighborhood of $a_0$. We keep $t$ independent of $u$ to vary the discrepancy continuously.

### Estimates on ordered integrals

Expand the product of densities in each rank-permutation integral. Consider terms with $p\ge1$ localized factors $u f_m$ and $\ell$ factors from $w(t,a)$, all other slots carrying the constant one. Uniformly near $a_0$, the bounds for these terms, including first derivatives in $a$, are

$$
\begin{cases}
0 & p=1,\\
O(mh^{p+1}t^\ell) & p\ge2.
\end{cases}
$$

To prove this, expand each polynomial into monomials, extracting $t^\ell$. Fix a permutation, the slots of all localized factors, a scale for each such factor, and one of the two horizontal centers for each bump. After separating the axes, integrate all nonlocalized variables. Between successive fixed coordinates the ordering gives an ordinary simplex integral of monomials. This leaves in each axis a polynomial in the $p$ ordered coordinates, of degree at most $N(L+1)$ with bounded coefficients. For $p=1$ the moment conditions give zero.

For $p\ge2$ consider first the horizontal integral. Choose a smallest radius $r_*$ among the $p$ factors, fix its center, and group all $k\ge1$ factors of this radius and center. Every other derivative is supported outside the corresponding bump interval. For a larger bump at the same center this follows from the central plateau and the dyadic scales. For a different center it follows from the separation of centers. Thus, after fixing all other arguments, the grouped factors either admit no ordering or range over the whole ordered simplex in that interval. The integral of their product against a constant is zero, since it equals the $k$-th power of the integral of one derivative divided by $k!$. Subtract the value of the polynomial with all grouped arguments fixed at the center. The remainder is $O(r_*)$ by the uniform derivative bound. All the rescaled derivatives have bounded $L^1$ norms. The horizontal integral is therefore $O(r_*)$, and the vertical integral is $O(s_*)$ with $s_*$ the smallest vertical radius.

For scale indices $j_1,\ldots,j_p$, let $b=\max j_i-\min j_i$. Then $r_*s_*=h2^{-b}$. Including the $p$ factors $\varepsilon h$ gives $O(h^{p+1}2^{-b})$ per assignment before the factor $t^\ell$. The number of scale assignments of spread $b$ is at most $m(b+1)^p$. Since $\sum_{b\ge0}(b+1)^p2^{-b}$ is finite for fixed $p$, this proves the claimed bounds.

### Solving the equations and retaining the discrepancy

For each row compare the divided equations with and without the localized perturbation. The estimates hold in $C^1$ in $a$ on a fixed small closed ball about $a_0$, uniformly for $0\le u\le1$.

* For $p=2$, the estimate is $O(R_m t^\ell)$ before division. This gives $O(M^{-2})$ after division by $t^2$, and also after division by $t^3$ if $\ell\ge1$. The remaining case $q_i=3$, $\ell=0$ vanishes by the third hypothesis.
* For $p=3$, $\ell=0$ the sum is zero. Reflection of the first coordinate makes each inversion law symmetric, and reflection of the second sends $f_m$ to $-f_m$. Thus every count probability at density $1+u f_m$ is even in $u$. For $\ell\ge1$ the bound after division is at most $O(mh^4/t^2)=O(h/M^2)$.
* For $p\ge4$ the bound after division is at most $O(mh^5/t^3)=O(\sqrt{h/m}/M^3)$.

Consequently the vector with entries $t^{-q_i}P_i(u f_m+w(t,a))$ is within $O(M^{-2})+o(1)$ of $G$ in $C^1$, where $m\to\infty$ for fixed $M$. First choose $M$ sufficiently large and then $m$ sufficiently large. A zero persists by invertibility at $a_0$. Explicitly, for the perturbed vector $J$ and $S=G'(a_0)^{-1}$, the map $a\mapsto a-SJ(a)$ has Lipschitz constant below $1/2$ on a sufficiently small closed ball and moves its center by less than half the radius. Its fixed point gives the required zero. The fixed point depends continuously on $u$ by uniform contraction, since the iterates starting from $a_0$ are continuous and converge uniformly.

The correction is $O(t)$ in sup norm and $t=o(mh)$. Hence $1/4\le\rho_{m,u}\le2$ for all sufficiently large $m$. Its rectangle discrepancy $d_m(u)$ is continuous in $u$ since a change in density by $\eta$ in $L^1$ changes the supremum by at most $\eta$. We have

$$
d_m(0)=O(t),\qquad d_m(1)\ge\varepsilon mh-O(t).
$$

Write $h_m=2^{-m-4}$ and $b_m=\varepsilon m h_m/2$. For large $m$, the interval $[b_{m+1},b_m]$ is covered by the values of $d_m(u)$, since $d_m(0)<b_{m+1}$ and $d_m(1)\ge b_m$. These intervals cover every sufficiently small positive discrepancy. Given a target $d$ in one such interval, choose $u$ with $d_m(u)=d$, so that $d\asymp mh_m$.

The corrected double-centered primitive differs from $uD_m$ by $O(t)$ uniformly. Its squared integral $R$ is therefore $O(R_m+t^2)=O(R_m)$ for fixed $M$. Since $W\le2R$ and $\mathbb E A^2\le8(W+R)$ by Cauchy–Schwarz and the uniform law of the cross corners, the sum of squares gives

$$
B-\frac1{24}=O(R_m)=O(mh_m^3)
=O\!\left(\frac{d^3}{\log^2(e/d)}\right).
$$

Here $\log(e/d)\asymp m$. This proves the matching upper bound. The positive discrepancy ensures that these smooth densities are nonuniform, so the associated metrics are curved.

## Reproduce the finite checks

Run **python3 scripts/verify_sharp.py** with the standard library. It checks the graph identities, the eight rank patterns and the quadratic cancellation in the two residue rows. It also compares the two sides of the sum of squares using exact rational integration on six checkerboard examples. Those examples are regression tests. The integral proof applies to every permuton.
