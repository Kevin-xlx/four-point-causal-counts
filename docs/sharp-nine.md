# Sharp discrepancy bounds under all nine-point constraints

Use the notation of [the nested-count theorem](sharp.md). For a permuton, let $d$ denote its maximum absolute rectangle discrepancy and let

$$
B=\Pr(N_4=3,\ N_3\in\{0,3\}),
$$

with $N_j$ the number of comparable pairs on the first $j$ sampled points.

**Theorem.** For each sufficiently small prescribed $d>0$, there is a smooth density between $1/4$ and $2$ with uniform marginals, discrepancy exactly $d$, and flat count distributions simultaneously for every sample size from two through nine, such that

$$
B-\frac1{24}\le C \frac{d^3}{\log^2(e/d)}
$$

for an absolute constant $C$. Together with the four-point lower bound, this determines the optimal order even with all these constraints.

We use the [nine-point construction](nine-point.md) for a finite-dimensional regular zero. To preserve the estimate at its quartic equation we place the perturbations near the four corners and arrange a cancellation in ordered triples.

## What is needed from the regular zero

Work with densities $1+w$ whose perturbations have zero marginals and are invariant under reflection of the first coordinate. Write $P_i(w)$ for the count equations of the nine-point construction. They are fixed linear combinations of differences from flat probabilities. We use the following facts.

* Vanishing of all rows gives the flat count laws through size nine throughout this symmetry class.
* For the polynomial family $w(t,a)=tU_a+t^2 V_a$, the vector with entries $t^{-q_i}P_i(w(t,a))$ extends smoothly to $t=0$. Its limiting map $G(a)$ has a zero $a_0$ with invertible derivative. The exponents $q_i$ are two for ordinary rows, three for the residue rows at seven and eight, and four for the residue row at nine.
* In each residue row the homogeneous terms of degrees below $q_i$ vanish for arbitrary perturbations, by cancellation of inversion residues after pinning fewer than $q_i$ positions. In particular these cancellations still hold for mixtures of localized and polynomial perturbations.

The degree in each coordinate of $U_a,V_a$ is bounded by a fixed $L$. Take an even integer $K\ge9(L+1)$.

## A bump with an extra moment condition

Choose an even $C^\infty$ function $g$ supported in $(-1,1)$ and identically one on $[-1/2,1/2]$, satisfying

$$
\int v^i g(v)\,dv=0\quad(0\le i<K),
\qquad \int g(v)^3\,dv=0.
$$

Here is a construction. For an even smooth cutoff $\chi$ of the same support and plateau, $g_0=(v^K\chi(v)/K!)^{(K)}$ satisfies the linear conditions by integration by parts. We will add a multiple of an even function $b$ supported where $1/2<|v|<1$, with the same vanishing linear moments and $\int b^3\ne0$.

Choose $K/2$ distinct locations in $(1/2,1)$ and at each place a smooth nonnegative bump and its reflection, the pair having total integral one. Choose their supports disjoint and sufficiently small that the matrix of even moments of orders $0,2,\ldots,K-2$ is invertible. This holds by convergence to the Vandermonde matrix on the squared locations. In an unused interval place one more pair of reflected nonnegative bumps of fixed shape and height, of width $\eta$. Its even moments are $O(\eta)$ and its cube has integral $c\eta$ with $c>0$. Subtract a linear combination of the fixed pairs to kill those moments. The coefficients are $O(\eta)$, so by disjointness the cube integral is $c\eta+O(\eta^3)$. Fix a sufficiently small $\eta$ to obtain $b$. The cubic polynomial $\int(g_0+z b)^3$ has nonzero leading coefficient and therefore has a real root. This gives $g$.

Every translated and rescaled derivative bump annihilates polynomials of degree at most $K$. We also have

$$
\int_{v_1<v_2<v_3} (1,v_1,v_2,v_3)
\prod_{i=1}^3 g'(v_i)\,dv_1\,dv_2\,dv_3
=\left(0,-\frac16,\frac13,-\frac16\right)\int g^3=0.
$$

Indeed, holding the first or last variable fixed, the other two integrate to $g(v)^2/2$. Holding the middle variable fixed gives $-g(v)^2$. One integration by parts yields the formula. Thus on an ordered triple of copies of the same derivative bump any affine function integrates to zero.

## Dyadic perturbations near the corners

For large integers $m$ put

$$
\lambda=2^{-3m/8},\qquad
J_m=\{j\in\mathbb Z:3m/8\le j\le5m/8\},\qquad
r_j=2^{-j-2},\quad s_j=2^{j-m-2},\quad h=r_js_j=2^{-m-4}.
$$

There are $|J_m|\asymp m$ scales and both radii are at most $\lambda/4$. Write $g_{r,c}(x)=g((x-c)/r)$ and set

$$
\begin{aligned}
\Phi_r&=g_{r,\lambda}-g_{r,1-\lambda},&
\Psi_s&=g_{s,\lambda}+g_{s,1-\lambda},\\
D_m(x,y)&=\varepsilon h\sum_{j\in J_m}\Phi_{r_j}(x)\Psi_{s_j}(y),&
f_m&=\partial_x\partial_yD_m.
\end{aligned}
$$

The horizontal derivative supports are disjoint between scales by the central plateau and the dyadic radii. Fix $\varepsilon>0$ with $\varepsilon\|g'\|_\infty^2\le1/2$. Then $|f_m|\le1/2$, $\|f_m\|_1=O(mh)$, and $f_m$ has zero marginals, is even under horizontal reflection and odd under vertical reflection. The primitive $D_m$ has zero line means. The larger horizontal bump at each center is constant on the support of every smaller one, so distinct scales are orthogonal. Consequently

$$
R_m=\int D_m^2\,dx\,dy
=4\varepsilon^2 |J_m| h^3\left(\int g^2\right)^2\asymp mh^3.
$$

For $1+f_m$ the rectangle from $(0,0)$ to $(\lambda,\lambda)$ has discrepancy $\varepsilon |J_m|h$. Every rectangular increment is $O(mh)$.

## Controlling the divided equations

Fix a large constant $M$, let $t=M\sqrt{R_m}$, and consider

$$
\rho_{m,u}=1+u f_m+w(t,a),\qquad 0\le u\le1.
$$

All estimates below hold uniformly in $u$ and in the $C^1$ norm with respect to $a$ on a fixed small ball about $a_0$. In the ordered-integral expansion of a row, take $p\ge1$ factors $u f_m$ and $\ell$ factors $w(t,a)$, with the remaining slots carrying one.

The [ordered-integral estimate](sharp.md#estimates-on-ordered-integrals) still gives zero for $p=1$ and $O(mh^{p+1}t^\ell)$ for $p\ge2$. To recall why, expand the polynomial factors into monomials, extract $t^\ell$ and integrate the nonlocalized variables. The result in each axis is polynomial on the ordered region, with degree at most $9(L+1)$ and bounded coefficients. For fixed scales and centers, group all derivative bumps having the smallest radius and a common center in each axis. Every other derivative in that axis is supported outside this group's interval. This uses only the plateau and separation of the two centers, valid also for these moving centers. Holding all other arguments fixed, the group therefore fills its entire ordered simplex whenever feasible. Its product integrates to zero against constants. Subtracting the polynomial with those arguments replaced by the center gives a bound proportional to the smallest radius in that axis. The rescaled derivatives have bounded $L^1$ norms. The two radii multiply to $h2^{-b}$ for scale spread $b=\max j_i-\min j_i$, and there are at most $m(b+1)^p$ scale assignments of that spread. This yields the estimate after including the $p$ factors $\varepsilon h$. For $p=1$ the linear moment conditions give exact cancellation.

Two refinements control the quartic row.

**Three localized factors.** A singleton smallest-radius group integrates to zero by the polynomial moment conditions. For a nonzero term, both the largest scale index and the smallest scale index must therefore occur at least twice, since the radii vary in opposite directions. With three factors this forces all three indices to agree. In either axis a split between the two centers would again give a singleton group, so all three bumps in each axis have the same center. Subtract the affine Taylor polynomial at the common center in each ordered integral. It integrates to zero by the ordered-triple formula. The remainders are $O(r_j^2)$ and $O(s_j^2)$, giving the improved bound

$$
O(mh^5t^\ell)\qquad(p=3).
$$

**Four localized factors and no polynomial factors in the nine-point residue row.** Pin the four marked positions and their four image ranks. If there are three consecutive unmarked positions, permuting the images in that block changes only its internal inversion count. The six orders have equal multiplicities in all three residue classes. This pinning contributes zero. The same applies to three consecutive unmarked image ranks by inversion of the permutation. Thus in each axis at most two free coordinates can occupy any gap between consecutive marked coordinates, including the two end gaps.

All four marked coordinates in each axis are within $2\lambda$ of an endpoint. At most one of the five gaps in that axis can have length greater than $4\lambda$. At least three of the five free coordinates must therefore lie in gaps of length at most $4\lambda$. The volume of their ordered integration region is $O(\lambda^3)$ in each axis. Bounding the remaining integrals by $\|f_m\|_1^4$ gives

$$
O\big((mh)^4\lambda^6\big)\qquad(p=4,\ \ell=0,\ q_i=4).
$$

Here $\lambda^6=O(h^{9/4})$, so this is $o(t^4)$ for fixed $M$.

The resulting errors after division by $t^{q_i}$ are as follows.

* For $p=2$ only $\ell\ge q_i-2$ can contribute by the residue cancellations. The bound is $O(mh^3/t^2)=O(M^{-2})$.
* For $p=3$ only $\ell\ge q_i-3$ can contribute. The bound is $O(mh^5/t^3)=O(\sqrt{h/m}/M^3)$.
* For $p=4$, apart from the special case just estimated, the same $O(mh^5/t^3)$ bound holds.
* For $p\ge5$ the bound is $O(mh^6/t^4)=O(1/(mM^4))$.

## Exact laws at each prescribed discrepancy

The divided map $J_{m,u}(a)$ differs from $G(a)$ in $C^1$ by $O(M^{-2})+o(1)$, with the limit in $m$ taken for fixed $M$. Put $S=G'(a_0)^{-1}$. On a sufficiently small fixed closed ball around $a_0$, first take $M$ large and then $m$ large. The map $a\mapsto a-SJ_{m,u}(a)$ has derivative norm below $1/2$ and moves $a_0$ by less than half the radius. Its fixed point solves every row and depends continuously on $u$ by uniform contraction.

The polynomial correction is $O(t)=o(mh)$ uniformly, so $1/4\le\rho_{m,u}\le2$ for large $m$. The discrepancy $d_m(u)$ is continuous with $d_m(0)=O(t)$ and $d_m(1)\ge\varepsilon |J_m|h-O(t)$. Write $h_m=2^{-m-4}$ and choose a small fixed $c_1>0$ so that $b_m=c_1 m h_m\le d_m(1)$ for large $m$. Then $d_m(0)<b_{m+1}$, so the intervals $[b_{m+1},b_m]$ are covered. Every sufficiently small prescribed $d>0$ is attained with $d\asymp mh_m$.

Finally the double-centered primitive of the corrected density differs from $uD_m$ by $O(t)$ uniformly. Its squared area integral $R$ is $O(R_m+t^2)=O(mh_m^3)$ for fixed $M$. By the [sum of squares](sharp.md#a-sum-of-squares-on-the-torus), the density bound gives $W\le2R$ and $\mathbb E A^2\le8(W+R)$. The flat four-point law gives $F=8B$. Therefore

$$
B-\frac1{24}=O(mh_m^3)
=O\!\left(\frac{d^3}{\log^2(e/d)}\right),
$$

as claimed.
