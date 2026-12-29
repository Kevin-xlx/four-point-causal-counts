# Four-point causal counts do not detect flatness

Sample four independent events by volume in a two-dimensional causal diamond. Keep the number of causally comparable pairs among the six pairs. There are smooth curved metrics for which this count has exactly the same distribution as in flat spacetime.

This note gives a local analytic construction and an exact-arithmetic check of its coefficients. The calculation was developed with OpenAI Codex. The result concerns a single diamond and its normalized volume measure. Priority remains open.

A separate construction matches all eleven [five-point comparable-pair count probabilities](five-point.md). That note also records the closest prior work found in the literature search.

## Setup

Use null coordinates $(u,v)$ on $(0,1)^2$ and the metric $g=-\rho(u,v)\,du\,dv$ with $\rho>0$. Here $g_{uv}=g_{vu}=-\rho/2$. Two points are causally comparable when the two coordinates order them in the same way, up to ties of probability zero. The normalized volume density is $\rho/\int\rho$. The curvature vanishes identically exactly when $\partial_u\partial_v\log\rho$ vanishes identically.

Sort the sampled points by $u$, then read their ranks in $v$ as a permutation $\pi$. Let $I$ be its inversion count and $N$ the number of comparable pairs. Then $N=6-I$. For the flat density $\rho=1$, the 24 permutations are equally likely, and the probability vector for $I$ is

$$
\frac{1}{24}(1,3,5,6,5,3,1).
$$

## Construction

Write $L_j(x)=P_j(2x-1)$ for the shifted Legendre polynomials. Take

$$
\rho_{s,t,h}(u,v)
=1+sL_2(u)L_2(v)+L_4(u)\bigl(tL_1(v)+hL_3(v)\bigr).
$$

The parameters are real and sufficiently small so the density is positive. Each marginal is uniform, since each nonconstant polynomial in the construction has mean zero. In particular $\int\rho=1$.

Let $p_k=\Pr(I=k)$. Two identities hold throughout this family.

1. Reflection $u\mapsto 1-u$ preserves the density and reverses the $u$ ranks, so $p_k=p_{6-k}$.
2. Even and odd permutations each have probability $1/2$. Indeed, on the region where both rank-coordinate lists are increasing, the signed sum of the permutation integrands is $\det[\rho(u_i,v_j)]_{i,j=1}^4$. The matrix has rank at most three because the density is a sum of three separated terms. Its determinant therefore vanishes pointwise.

For the second identity, the same ordered integration region and factor of $4!$ apply to every permutation. With the two identities, $p_2=1/4-p_0$ and $p_3=1/2-2p_1$. Thus it suffices to match $p_0=1/24$ and $p_1=1/8$.

## Matching both probabilities

For a rank permutation $\pi$, set $\Delta=\{0<x_1<x_2<x_3<x_4<1\}$. Its probability is

$$
4!\int_{\Delta\times\Delta}\prod_{i=1}^4\rho(u_i,v_{\pi(i)})\,du\,dv .
$$

Expand the product and integrate one monomial at a time. For exponents $m_i\geq0$, the integral of $\prod_i x_i^{m_i}$ over $\Delta$ is $\prod_{j=1}^4(j+\sum_{i=1}^j m_i)^{-1}$, by successive integration. The resulting coefficients needed below are

| Coefficient | $p_0$ | $p_1$ |
| --- | ---: | ---: |
| constant | $1/24$ | $1/8$ |
| $s$ | $1/150$ | $1/150$ |
| $t$ or $h$ | $0$ | $0$ |
| $t^2$ | $1/6930$ | $1/6930$ |
| $th$ | $-1/13860$ | $2/24255$ |
| $h^2$ | $1/41580$ | $-2/72765$ |

Put $s=t^2a$ and $h=tb$. Set $G_k(a,b,t)=(p_k-p_k(0,0,0))/t^2$ after the substitution. Each quotient extends to a polynomial at $t=0$. The table gives $G_0=G_1=0$ at $(a,b,t)=(-5/231,0,0)$. The Jacobian of $(G_0,G_1)$ in $(a,b)$ there is

$$
\begin{pmatrix}
1/150 & -1/13860 \\
1/150 & 2/24255
\end{pmatrix}.
$$

Its determinant is $1/(150\cdot6468)$. The analytic implicit function theorem supplies $a(t)$ and $b(t)$ near zero, with $a(0)=-5/231$ and $b(0)=0$, giving the two desired probabilities exactly. Reflection of $v$ changes $(t,h)$ to $(-t,-h)$ and replaces $I$ by $6-I$. The $u$ symmetry already preserves that count distribution, so the quotients are even in $t$. Local uniqueness then gives $a(t)=a(0)+O(t^2)$ and $b(t)=O(t^2)$.

Along the resulting branch the mixed derivative of $\log\rho$ is

$$
\partial_u\partial_v\log\rho=2tL'_4(u)+O(t^2).
$$

Choose an interior $u$ with $L'_4(u)\ne0$. The mixed derivative there is nonzero for all sufficiently small nonzero $t$. This gives curved metrics whose comparable-pair count has the flat distribution.

## A finer statistic distinguishes the examples

Consider the event that the four-point order, up to relabelling, is a chain, a four-element order with three incomparable elements below a common maximum, its dual, two disjoint two-element chains, a three-element chain with an isolated point, a complete two-by-two bipartite order, or an antichain. The corresponding rank permutations are $1234,1432,2143,2341,3214,3412,4123,4321$, with $2341$ and $4123$ representing the same three-element chain with an isolated point. The event has flat probability $1/3$. In the constructed family, it has probability

$$
\frac13+\frac{2}{3465}t^2+O(t^4).
$$

The script checks the coefficients of $s$ and $t^2$ in the event before substitution. The eight permutations form the set in Theorem 7 of Chan, Král’, Noel, Pehova, Sharifzadeh, and Volec's [Characterization of quasirandom permutations by a pattern sum](https://arxiv.org/abs/1909.11027). The count statistic loses information that their four-point test uses.

## Reproduce the algebra

Run **python3 verify.py** with Python 3. The script uses only the standard library. It enumerates the sample permutations, integrates the monomials with rational arithmetic, and checks the displayed coefficients, the symmetry and parity identities, and the finer statistic.

## Related work

- Roy, Sinha, and Surya studied curvature corrections for chain abundances in [The Discrete Geometry of a Small Causal Diamond](https://arxiv.org/abs/1212.0631).
- Král’ and Pikhurko showed that the full set of four-point permutation densities determines the uniform permuton in [Quasirandom permutations are characterized by 4-point densities](https://arxiv.org/abs/1205.3074).
- Desai's [Finite forcibility of the uniform permutation graphon](https://doi.org/10.5281/zenodo.25521088) reports a four-vertex match in a broader graphon class. Its abstract describes a construction with induced five-cycles. The construction here stays within smooth positive coordinate densities and matches the pair count.
