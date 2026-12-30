# One nonuniform density matches every inversion-count law through eight points

**Theorem.** There are strictly positive, nonconstant polynomial densities on the unit square, with uniform marginals and degree at most ten in each variable, for which

$$
\mathbb E_\rho z^{I_n}=\frac{1}{n!}\prod_{j=1}^n(1+z+\cdots+z^{j-1})
\qquad (2\le n\le 8).
$$

Here $I_n$ counts inversions of the second-coordinate ranks after sorting $n$ independent samples by their first coordinate. The same density works for all seven sample sizes. Such densities exist arbitrarily close to $1$ in every fixed smooth norm.

The right side is the uniform law's generating polynomial, by inserting the next largest symbol at a uniform position. Equivalently, these examples have the usual Mahonian distributions. In the [metric setting](four-point.md), the number of comparable pairs is $\binom n2-I_n$, and the metrics are curved. This result concerns the separate marginal laws of the counts. A [nested statistic](sharp.md) distinguishes the examples already at four points.

There is a stronger local conclusion. Within the class symmetric under $u\mapsto 1-u$, the flat vector is an **interior point** in the 25 independent count coordinates through eight points. Its preimage contains smooth families of arbitrarily large finite dimension.

This is a computer-assisted proof. The exact finite certificate is in [verify_simultaneous.py](../scripts/verify_simultaneous.py). The reductions, contraction argument and use of the analytic implicit function theorem are given below.

## 1. Which equations to solve

Put $D_n=\binom n2$, $p_{n,k}=\Pr(I_n=k)$ and $\Delta_n(z)=\sum_k(p_{n,k}-p^*_{n,k})z^k$, where stars refer to the uniform density. We use only densities symmetric in $u$ under reflection. The [reconstruction argument](dimension.md#why-the-listed-probabilities-suffice) shows that if all smaller sample sizes match, then with $m=\lfloor n/2\rfloor$,

$$
\Delta_n(z)=z^{D_n}\Delta_n(1/z),\qquad
(1-z)^{2m}(1+z)^m\mid\Delta_n(z).
$$

The symmetry comes from reversing the first order. Independent choices of side after folding the first coordinate give the factors at $-1$. Lower cumulants, each supported on connected edge sets, give the factors at $1$. The two-point law is automatic.

Use 23 ordinary equations $n!(p_{n,k}-p^*_{n,k})=0$ in the following ranges, together with two residue equations.

| $n$ | Ordinary indices $k$ | Extra equation |
| --- | --- | --- |
| 3 | 0 | |
| 4 | 0 | |
| 5 | 0, 1, 2 | |
| 6 | 0 through 3 | |
| 7 | 0 through 5 | $R_7=0$ |
| 8 | 0 through 7 | $R_8=0$ |

Define $R_n=n!\sum_k w_k(p_{n,k}-p^*_{n,k})$, with $w_k$ periodic of period three and $(w_0,w_1,w_2)=(1,0,-1)$. The ordinary rows suffice up to size six by the degree bound above. At sizes seven and eight, after the ordinary rows and all smaller laws match, the only possibilities are respectively

$$
c z^6(1-z)^6(1+z)^3,\qquad c z^8(1-z)^8(1+z)^4.
$$

At a primitive cube root $\omega$ these evaluate to $27c$ and $81c\omega^2$. For any real polynomial the constant coefficient of its value in the real basis $1,\omega$ is the sum of coefficients in residue class zero minus the sum in class two. Thus each residue row kills the remaining scalar. This proves sufficiency by induction. It also gives an invertible change from the coordinates in [dimension.md](dimension.md), since the missing low coefficient at each step enters with a nonzero multiplier given all earlier coordinates.

## 2. Why two rows start at degree three

For a permutation $\pi$ of $n$ symbols, its probability at density $\rho$ is

$$
n!\int_{u_1<\cdots<u_n}\int_{v_1<\cdots<v_n}
\prod_{i=1}^n\rho(u_i,v_{\pi(i)})\,dv\,du
$$

over the unit intervals. With $\rho=1+w$, a term of degree $r$ fixes $r$ positions and their images. Its integral is independent of the remaining images. For $n=7,8$, after any pinning of at most two positions to distinct images, the numbers of completions in the three inversion residue classes are equal. Consequently every term of degree at most two vanishes in $R_n$, for arbitrary $w$.

Here is a finite way to verify the cancellation. With zero-based ranks, choose the first image $k$ allowed by the pins. Delete that position and image, decrease later position indices by one and decrease ranks above $k$ by one. The first position contributes $k$ inversions. Sum the three-count vectors of the smaller problems shifted cyclically by $k$, starting from $(1,0,0)$ at size zero. The certificate checks all pins. At size seven it checks 882 two-position assignments and at size eight it checks 1,568. [verify_sharp.py](../scripts/verify_sharp.py) also checks the needed differences by direct permutation enumeration.

## 3. Perturbation and limiting system

Write $E_{ab}(u,v)=P_a(2u-1)P_b(2v-1)$ with $P_j$ the ordinary Legendre polynomial. Define

$$
\begin{aligned}
X(x)&=\sum_{a\in\{2,4,6,8,10\}}\sum_{b\in\{1,3,5,7,9\}}x_{ab}E_{ab},\\
Y(y)&=y_1(E_{24}-E_{42})+y_2E_{28},\\
Z(c)&=\sum_{a,b\in\{2,4,6\},\ a\le b} c_{ab}E_{ab},\\
\rho&=1+t(X(x)+Y(y))+t^2 Z(c).
\end{aligned}
$$

All modes have zero marginal integrals and even first degree. List the 25 components of $x$ in row-major order starting at zero. Fix indices $(3,9,13,17,18,19,23,24)$ to $(1,1,4,2,5,-1,3,-1)$ and let the other 17 vary. Together with $c$ and $y$ this gives 25 variables.

Every ordinary row has zero linear term in $X+Y$. Reflection of $v$ changes the sign of $X$ and preserves each count probability in the presence of the first-coordinate symmetry. Swapping coordinates preserves inversions and negates $E_{24}-E_{42}$. Finally, $E_{28}$ integrates to zero in the first variation because the one-point rank weights are polynomials of degree at most $n-1\le7$ in $v$.

Divide the ordinary rows by $t^2$ and the residue rows by $t^3$. All quotients are polynomials in the variables including $t$. At $t=0$ the ordinary rows have the form

$$
L c+Q(x)+Q_Y(y),\qquad Q_i(x)=x^\top H_i x.
$$

There are no mixed $X,Y$ terms by reflection of $v$. At the same limit the residue rows are cubic in $X+Y$ and independent of $c$. They vanish at $y=0$ by the same reflection, and their derivatives in $y$ there form the matrix

$$
A_{nj}(x)=x^\top C_{nj}x,\qquad n=7,8,\quad j=1,2.
$$

Only the terms with two $X$ slots and one specified $Y$ slot enter $C$. Thus it suffices to solve $Lc+Q(x)=0$ regularly and to prove $A(x)$ invertible at that solution. The full limiting Jacobian in the order $(c,x_{\rm free},y)$ is block diagonal there.

## 4. Reconstructing the matrices

Let $U_1<\cdots<U_n$ be uniform order statistics. For distinct slots $i_1,\dots,i_r$ and degrees $a_1,\dots,a_r$ write

$$
M(i_1,\ldots,i_r\,;\,a_1,\ldots,a_r)=
\mathbb E\prod_{\ell=1}^r P_{a_\ell}(2U_{i_\ell}-1).
$$

The factor $n!$ in our equations converts the probability of each permutation to a product expectation over two independent order-statistic vectors. Each slot assignment therefore contributes the product of $M$ on the indicated positions and $M$ on their images, with second-coordinate degrees in the corresponding order.

* For $L$, sum over one slot and permutations in the inversion bucket.
* For $H$, choose the two positions $i<j$, assign two modes in that order and sum over the bucket. Average the resulting matrix with its transpose, preserving the quadratic form.
* For $C$, additionally choose a third distinct position for the specified even mode and weight each permutation by $w_{I_n}$. Take the indicated difference for $y_1$. This includes every choice of the special slot exactly once.

The checker integrates each degree word recursively. Start at $f_0=1$ and use $f_i(x)=\int_0^x f_{i-1}(s)P_{a_i}(2s-1)\,ds$ with degree zero in unused slots. The moment is $n! f_n(1)$. The coefficients of the shifted polynomial are $(-1)^{d-k}\binom dk\binom{d+k}k$. In the divided-power basis $x^j/j!$ integration just shifts an index. The largest possible degree is $n+30$, so multiplying each moment by $(n+30)!/n!$ permits integer arithmetic until the final division.

## 5. Certifying a regular root

Let $x_0$ be the rational vector named **CENTER** in the checker. Its entries are integers divided by $10^{11}$. The box has radius $r=10^{-8}$ in the infinity norm of the 17 free coordinates. Define

$$
J=[L\mid D_{\rm free} Q(x_0)],\qquad
\begin{pmatrix}T\\ B\end{pmatrix}=J^{-1},
$$

with $T$ the first six rows. Exact elimination succeeds, so $TL=I$, $BL=0$, and $B D_{\rm free}Q(x_0)=I$. Writing $u$ for the free coordinates of $x$, consider the map $u\mapsto u-BQ(x)$. The following strict bounds are checked with rational comparisons.

| Quantity | Upper bound |
| --- | ---: |
| $\lVert BQ(x_0)\rVert_\infty$ | $10^{-9}$ |
| $2r\max_a\sum_{i,j\ \mathrm{free}}\lvert\sum_b B_{ab}(H_b)_{ij}\rvert$ | $10^{-5}$ |
| $\lVert\,\lvert A(x_0)^{-1}\rvert\, e\rVert_\infty$ | $10^{-6}$ |

In the last line bars on a matrix denote entrywise absolute values. For a symmetric matrix $C$ let

$$
E(C)=2r\sum_{i\ \mathrm{free}}|(Cx_0)_i|
+r^2\sum_{i,j\ \mathrm{free}}|C_{ij}|,\qquad
e_n=\sum_j E(C_{nj}).
$$

The first bound controls movement of the center. The second controls the derivative norm everywhere in the box by the quadratic formula and the identity at the center. Their combination gives a strict contraction of the closed box into itself. At its fixed point $x_*$, $BQ(x_*)=0$ and $B D_{\rm free} Q(x_*)$ is invertible. Taking $c_*=-TQ(x_*)$ solves all 23 rows. Multiplication by $J^{-1}$ makes their Jacobian block upper triangular with invertible diagonal blocks.

For the last bound, $E(C)$ controls the change of the form throughout the box. Thus $\lVert A(x_0)^{-1}(A(x)-A(x_0))\rVert_\infty<1$ in induced matrix norm. This proves $A(x_*)$ invertible, completing the regularity proof at $(c_*,x_*,0)$.

## 6. From the certificate to exact probability laws

The analytic implicit function theorem applied to the 25 divided equations yields a real analytic solution for all sufficiently small $t$. Returning to the original equations proves the stated equalities exactly. The density stays positive by uniform convergence to $1$, and the fixed coefficient of $E_{2,7}$ is $t$. Orthogonality thus ensures nonuniformity for $t\ne0$. With uniform marginals a product density must be constant, so $\partial_u\partial_v\log\rho$ cannot vanish identically.

For small fixed $t\ne0$ the parameter Jacobian remains invertible. Undoing the nonzero row scalings preserves rank. The inverse function theorem now gives a neighborhood of the flat vector in the 25 coordinates. One can also add arbitrary finitely many independent modes of even first degree above ten and positive second degree. The same 25 parameters absorb these additions locally by the implicit function theorem, and orthogonality distinguishes the resulting densities. This proves the assertions on interiority and the size of the fiber.

## Reproduction and limits

Run **python3 scripts/verify_simultaneous.py** in the repository root. The inputs are the modes, the rational center, the index lists and the displayed inequalities. No floating-point root finder is required. [audit_coefficients.py](../scripts/audit_coefficients.py) separately enumerates all permutations and uses the ordinary monomial integration formula modulo $1\,000\,003$ to catch implementation mistakes. The rational certificate carries the proof.

At nine points, the same residue cancellation persists even after pinning three positions, as checked in the final independent step of the main script. That residue equation has no cubic term at the uniform density. The [nine-point proof](nine-point.md) resolves this difficulty with a fourth-order calculation and a new regular zero. A single nonuniform density matching all sizes remains an open question here.
