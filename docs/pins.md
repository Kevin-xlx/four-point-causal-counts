# Inversion counts with prescribed entries

A **pin** specifies one entry $\pi(a_i)=b_i$ of a permutation in $S_n$. Suppose that we fix $r$ such entries, with distinct positions and distinct values, and choose uniformly from the $(n-r)!$ completions. When is the inversion count still uniform modulo $m$ for every choice of pins?

For $m\ge2$ the exact threshold is

$$
\boxed{n\ge(m-1)(r+1)+1.}
$$

For example, with $\pi(2)=2$ and $\pi(4)=4$ at size six, direct enumeration gives $(7,10,7)$ completions with inversion residues $(0,1,2)$ modulo three. At size seven the same pins give $(40,40,40)$. From size seven onward, every pair of pins leaves the three residues equally likely. A diagonal form gives the threshold, the multiplicities of all common cyclotomic factors and the first Taylor degree at which a perturbed sampling density can affect these root-of-unity tests.

## Matrices for a fixed relative order

Fix $0\le r\le n$ and a permutation $\sigma$ of $1,\ldots,r$. Choose $r$ positions and $r$ values in a permutation of size $n$. Label the positions $y_1,\ldots,y_r$ from left to right and require that in increasing order of the pinned values the labels read $y_{\sigma(1)},\ldots,y_{\sigma(r)}$. Write $x$ for each unpinned position or value. The position and value words then have the form

$$
x^{e_1}y_1\cdots x^{e_r}y_r x^{e_{r+1}},
\qquad
x^{f_1}y_{\sigma(1)}\cdots x^{f_r}y_{\sigma(r)} x^{f_{r+1}},
$$

where $e$ and $f$ range independently over weak compositions of $n-r$ into $r+1$ parts. Here a weak composition is an ordered list of nonnegative integers summing to $n-r$. For each pair define

$$
K_\sigma(e,f)=\sum_{\pi\text{ completing the pins}} q^{\operatorname{inv}(\pi)}.
$$

Thus $K_\sigma$ is a square matrix of size $\binom nr$. Put $[j]_q=1+q+\cdots+q^{j-1}$ and $[a]_q!=\prod_{j=1}^a[j]_q$, with every empty product equal to one. The entries lie in $\mathbb Z[q]$. All ranks below are over $\mathbb C$ after specialization.

**Diagonal form.** Over $\mathbb Z[q,q^{-1}]$, invertible row and column operations take $K_\sigma$ to a diagonal matrix indexed by the same weak compositions, with entries

$$
D_a=[a_{r+1}]_q!\prod_{i=1}^r
\left([a_i]_q!\prod_{h=2}^{a_i+1}(1-q^h)\right).
$$

When $\sigma$ is the identity, the operations are already invertible over $\mathbb Z[q]$. The displayed diagonal need not be in divisibility order.

The endpoint cases agree with the statement. For $r=0$ the sole entry is $[n]_q!$, including $1$ at $n=0$. For $r=n$ the sole entry is $q^{\operatorname{inv}(\sigma)}$, a unit in the Laurent polynomial ring.

## Proof of the diagonal form

Use ordinary juxtaposition for concatenation. The quantum shuffle product $u\star v$ is the sum of all interleavings preserving the order within each word, with weight $q^b$ if $b$ pairs of letters from different words appear in reverse block order. Distinct interleavings that give the same word contribute separately. The product is associative because each interleaving of several blocks can be built uniquely in either grouping, and its total weight counts each crossing once. A product of single letters in the order of the position word has the coefficient $K_\sigma(e,f)$ on the value word. Indeed, tracking source positions in value order gives $\pi^{-1}$ for a unique completion $\pi$, and $\operatorname{inv}(\pi^{-1})=\operatorname{inv}(\pi)$.

For a single marker define $Z_0(y)=y$ and

$$
Z_{j+1}(y)=x\star Z_j(y)-q^{j+1} Z_j(y)\star x.
$$

Inserting one letter gives

$$
\begin{aligned}
x\star(x^j y)&=[j+1]_q x^{j+1}y+q^{j+1}x^j yx,\\
(x^j y)\star x&=q[j+1]_q x^{j+1}y+x^j yx.
\end{aligned}
$$

Consequently $Z_j(y)=[j]_q!\prod_{h=2}^{j+1}(1-q^h)\,x^j y$. Also $x^{\star j}=[j]_q!\,x^j$, where the zeroth power is the empty word.

For each row index $a$ consider the product

$$
Z_{a_1}(y_1)\star\cdots\star Z_{a_r}(y_r)\star x^{\star a_{r+1}}.
$$

Expanding the recursion in products of single letters expresses the coefficients on the target words as a row combination of $K_\sigma$. Its leading term has all $a_i$ letters $x$ preceding their own marker $y_i$ and has coefficient one. Every other term moves one or more letters $x$ to the right of their marker, decreasing the first changed gap. Thus the change of rows is unitriangular in lexicographic order.

Using the explicit evaluation of each $Z_j$ instead gives a factor $D_a$ times the shuffle of the blocks $x^{a_i}y_i$ and the final block $x^{a_{r+1}}$. Let $U(a,f)$ be the coefficient of the target word in this last shuffle. By the time the first $j$ target markers appear, all the letters $x$ in their own blocks must already have appeared. Hence a nonzero entry requires

$$
\sum_{i=1}^j f_i\ \ge\ \sum_{i=1}^j a_{\sigma(i)}\qquad(1\le j\le r).
$$

Equality throughout forces the unique interleaving of whole blocks in the target order followed by the last block. Its weight is

$$
q^{\sum_{i<j,\ \sigma(i)>\sigma(j)}
(a_{\sigma(i)}+1)(a_{\sigma(j)}+1)}.
$$

Thus, with columns in lexicographic order, $U$ is triangular after reordering its rows lexicographically by the vector $(a_{\sigma(1)},\ldots,a_{\sigma(r)},a_{r+1})$, with diagonal entries powers of $q$. It is invertible over the Laurent polynomial ring, and over the polynomial ring when $\sigma$ is the identity. The transformed matrix is $\operatorname{diag}(D_a)U$, proving the claim.

## Determinants, ranks and minors

Keeping the diagonal powers of $q$ in the proof gives

$$
\det K_\sigma=\pm q^{\binom{n+2}{r+2}\operatorname{inv}(\sigma)}\prod_a D_a.
$$

For each pair of distinct marker indices $i,j$ the sum of $(a_i+1)(a_j+1)$ over the compositions is $[t^{n-r}](1-t)^{-r-3}=\binom{n+2}{r+2}$. The sign is the sign of the permutation reordering the rows of $U$ when both original axes use the same lexicographic order.

Since $[j]_q=(1-q^j)/(1-q)$, for every $d\ge2$ the exponent of the cyclotomic polynomial $\Phi_d$ in $D_a$ is

$$
v_d(a)=\left\lfloor\frac{a_{r+1}}d\right\rfloor+
\sum_{i=1}^r\left(\left\lfloor\frac{a_i}d\right\rfloor+
\left\lfloor\frac{a_i+1}d\right\rfloor\right).
$$

At a primitive $d$th root, the rank of each $K_\sigma$ is the number of vectors with $a_i\le d-2$ for $i\le r$ and $a_{r+1}\le d-1$, namely

$$
[t^{n-r}]\left(\sum_{j=0}^{d-2}t^j\right)^r\left(\sum_{j=0}^{d-1}t^j\right).
$$

In particular, at a primitive cube root the zero matrix occurs exactly when $n\ge 2r+3$. For $r=4$ and $n=9$ each $126\times126$ matrix has rank five. More generally, for $1\le k\le\binom nr$ the exponent of $\Phi_d$ in the gcd of the $k\times k$ minors is the sum of the $k$ smallest $v_d(a)$, counted with multiplicity. Indeed invertible operations preserve the ideals generated by minors in the Laurent polynomial ring, and $q$ is relatively prime to $\Phi_d$.

## Common factors and uniform residues

For the gcd of the entries use the inequalities $a_i\le d-2+d\lfloor(a_i+1)/d\rfloor$ for $i\le r$ and $a_{r+1}\le d-1+d\lfloor a_{r+1}/d\rfloor$. Summing gives $n\le(d-1)(r+1)+dv_d(a)$, whence

$$
e_d(n,r):=\min_a v_d(a)=\max\left(0,\left\lfloor\frac{n-(d-1)r}d\right\rfloor\right).
$$

Equality follows by putting as many of the $n-r$ unmarked letters as possible into the first $r$ gaps, with capacity $d-2$ each. The final gap then contains $\max(0,n-(d-1)r)$ letters. When both words start with all their markers, the matrix entry is $q^{\operatorname{inv}(\sigma)}[n-r]_q!$, and every completion has at least $\operatorname{inv}(\sigma)$ inversions. This determines the power of $q$ and excludes all other factors. Thus for fixed $\sigma$ the monic gcd is

$$
q^{\operatorname{inv}(\sigma)}
\prod_{d=2}^n \Phi_d(q)^{e_d(n,r)}.
$$

Taking all marker orders removes the initial power of $q$.

Write $M_{a,b}(q)$ for the enumerator of arbitrary pins $\pi(a_i)=b_i$ specified by ordered tuples $a,b$. Each such polynomial is an entry of a $K_\sigma$. The probability generating function for uniform completions is $M_{a,b}(q)/(n-r)!$. Finite Fourier inversion on the residues modulo $m$ shows that uniformity is equivalent to vanishing at all nonidentity $m$th roots of unity. Thus all choices give uniformity exactly when $e_d(n,r)>0$ for every divisor $d>1$ of $m$. The strongest condition is at $d=m$, proving the threshold. Below it, for each fixed relative order $\sigma$ at least one choice fails, since the factor $q^{\operatorname{inv}(\sigma)}$ is nonzero at roots of unity.

## Exact Taylor orders for random samples

Let $P_n(q,\rho)$ denote the generating polynomial of inversions among $n$ independent points of density $\rho$ on the unit square, sorted in the first coordinate and ranked in the second. Fix a primitive $d$th root $\zeta$ with $2\le d\le n$. For $0\le j<\lfloor n/d\rfloor$ the first nonzero Taylor degree at $\rho=1$ of the functional $\partial_q^j P_n(\zeta,\rho)$ is

$$
r_* = \min\{r:e_d(n,r)\le j\}
=\left\lceil\frac{n-d(j+1)+1}{d-1}\right\rceil.
$$

This means all lower total degrees vanish and some smooth perturbation realizes degree $r_*$, even with uniform marginals. Additional reflection symmetry preserves the vanishing but may restrict which witnesses are available.

For example, at a primitive cube root the first degrees in the unrestricted class are

| $n$ | $P_n(\zeta,\rho)$ | $\partial_q P_n(\zeta,\rho)$ | $\partial_q^2 P_n(\zeta,\rho)$ |
|---:|---:|---:|---:|
| 7 | 3 | 1 | 0 |
| 8 | 3 | 2 | 0 |
| 9 | 4 | 2 | 1 |
| 10 | 4 | 3 | 1 |

Here degree zero means a nonzero value at the uniform density, since $P_n(q,1)=[n]_q!/n!$. In particular, quadratic expansions miss this cube-root constraint throughout sizes seven to ten.

**Proof.** Extend $P_n$ to unnormalized densities by integrating against the $n$-fold product. Fix $r$ labelled points $z_i=(u_i,v_i)$ with distinct coordinates on each axis, and sample the other $N=n-r$ points uniformly. In each axis the fixed coordinates cut $[0,1]$ into $r+1$ gaps, with lengths $U$ and $V$ respectively. The vectors $\alpha,\beta$ of counts of random points in those gaps are independent multinomials with weights

$$
B_\alpha(U)=\frac{N!}{\prod_i\alpha_i!}\prod_i U_i^{\alpha_i},\qquad
B_\beta(V)=\frac{N!}{\prod_i\beta_i!}\prod_i V_i^{\beta_i}.
$$

These counts and the two fixed label orders determine the position tuples $a(\alpha),b(\beta)$. The unmarked labels have independent uniform orders along the axes, giving a uniform completion. Hence the conditional generating polynomial is

$$
G_r(q,z_1,\ldots,z_r)=\frac1{N!}
\sum_{\alpha,\beta}B_\alpha(U)B_\beta(V)M_{a(\alpha),b(\beta)}(q).
$$

The mixed derivative in $r$ density directions is $n!/N!$ times the integral of $G_r$ against their product, by expansion of the sampling integral. For $r<r_*$ each pinned polynomial has multiplicity greater than $j$, so its $j$th derivative vanishes at $\zeta$. At $r=r_*$ the minimum multiplicity is exactly $j$, since increasing $r$ by one decreases $e_d$ by at most one. Choose pins attaining this minimum and take their two label orders. The products $B_\alpha(U)B_\beta(V)$ are linearly independent on the product of open simplices. Indeed, separate homogeneity extends any vanishing linear combination to the full positive orthants, where distinct monomials are independent. Thus $\partial_q^j G_r(\zeta)$ is nonzero somewhere in this order region.

Smooth real bumps of integral one concentrated at those labelled points give a nonzero mixed derivative by continuity there. Taking a real linear combination of the bumps gives a single direction $h$ realizing that degree, since the mixed coefficient in their parameters is nonzero. Normalize $1+th$ to mass one and transform each axis by its own marginal distribution function. For small $t$ this gives a smooth positive family with uniform marginals. Normalization multiplies the functional by $(1+t\int h)^{-n}$ and the coordinate changes preserve all ranks. Thus the leading nonzero term persists. Since lower derivatives vanish in the entire ambient space, the tangent direction of this family alone realizes that term on a straight line with uniform marginals.

## The $q$-permanent at rank one

For a matrix $A$ of commuting entries define

$$
\operatorname{per}_q(A)=\sum_{\pi\in S_n}q^{\operatorname{inv}(\pi)}\prod_{i=1}^n A_{i,\pi(i)}.
$$

At a primitive $d$th root $\zeta$, $2\le d\le n$, the order of vanishing of $\operatorname{per}_\zeta$ in the matrix entries at every rank-one matrix with no zero entries is exactly

$$
\left\lfloor\frac{n-1}{d-1}\right\rfloor.
$$

Indeed let $J$ be the all-ones matrix and expand $\operatorname{per}_q(J+X)$. Its degree-$r$ monomials use $r$ distinct rows and columns, and the coefficient of $\prod_{i=1}^r X_{a_i,b_i}$ is $M_{a,b}(q)$. The first degree with a nonzero coefficient at $\zeta$ is the preceding $r_*$ with $j=0$, giving the displayed formula. Invertible row and column scalings take $J$ to every indicated matrix and multiply the polynomial by a nonzero constant. For $d=2$ this recovers the order $n-1$ for the determinant.

## Verification and related work

Run **python3 scripts/verify_pins.py** with Python 3.9 or later. The [script](../scripts/verify_pins.py) enumerates every pinning through size seven and computes the gcd across all relative orders directly by integer polynomial arithmetic. Run **python3 scripts/verify_pin_matrix.py** for a separate [test](../scripts/verify_pin_matrix.py) of the rank and determinant formulas for all 1,079 blocks through size six, including the empty permutation, modulo 421. The proofs above apply at every size.

The shuffle used here is the scalar case of the quantum shuffle product described by [Jian, Rosso and Zhang, p. 3](https://arxiv.org/pdf/0908.0083#page=3). The full matrix $(M_{a,b})$ on ordered $r$-tuples appears by taking all parameters equal in [Meljanac and Svrtan, Proposition 1.6.1](https://arxiv.org/pdf/math-ph/0304040#page=11) with letter multiplicities $(n-r,1,\ldots,1)$, omitting a zero multiplicity.

Equivalently, up to transposition this full matrix represents $\sum_{\pi\in S_n}q^{\operatorname{inv}(\pi)}\pi$ acting on ordered tuples. Grouping rows and columns by the label orders of the tuples gives an $r!\times r!$ array of blocks of the form $K_\sigma$, by relabelling positions in increasing order inside each block. The diagonal form and minor formulas apply to each block individually. For the full matrix, taking the gcd across all blocks yields the first Smith invariant over $\mathbb Q[q]$. The operations on individual blocks need not be compatible on shared rows or columns, so the higher Smith invariants of the full matrix remain outside this argument.

[Stanley, Section 7](https://arxiv.org/pdf/1602.00166#page=14) discusses the corresponding operator on the regular representation and its irreducible blocks. A limited search on inversion residues, prescribed positions, quantum shuffles and these matrix formulations did not locate the diagonal formula. Priority remains unverified.
