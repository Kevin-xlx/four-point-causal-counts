# A nonuniform density with all eight count laws through size nine

**Theorem.** There exist positive nonconstant polynomial densities $\rho$ on $[0,1]^2$ with both marginals uniform, invariant under $u\mapsto 1-u$, of degree at most twelve in each variable, such that

$$
\mathbb E_\rho z^{I_n}=\frac1{n!}\prod_{j=1}^n(1+z+\cdots+z^{j-1})
\qquad(2\le n\le9).
$$

Here $I_n$ counts inversions of the second-coordinate ranks after sorting $n$ independent samples by their first coordinates. A single density works at all eight sizes. The equalities concern the individual laws. The [joint law of a nested pair of counts](sharp.md) already distinguishes the examples at four points.

These densities exist arbitrarily close to $1$ in every fixed smooth norm. In the reflected class, the flat vector is an interior point in the 38 [independent count coordinates](dimension.md) through nine. Its preimage contains smooth families of arbitrarily large finite dimension. In the [causal diamond](four-point.md#setup), this gives curved metrics with the flat comparable-pair laws.

The new difficulty beyond [eight points](simultaneous.md) is a quartic equation. The [pinning theorem](pins.md) explains its order and the small matrices that compute it. We give a computer-assisted proof with a [rational certificate](../scripts/verify_nine.py) and [integer tensor code](../scripts/quartic_nine.py). The argument does not require convergence of a numerical search.

## 1. The 38 equations

Put $p_{n,k}=\Pr(I_n=k)$ and let a star denote the uniform density. Write $\Delta_n(z)=\sum_k(p_{n,k}-p^*_{n,k})z^k$. Impose the ordinary equations $n!(p_{n,k}-p^*_{n,k})=0$ for the indicated indices, and three residue equations

$$
R_n=n!\sum_k w_k(p_{n,k}-p^*_{n,k})=0,\qquad
w_{3j}=1,\quad w_{3j+1}=0,\quad w_{3j+2}=-1.
$$

| Size | Ordinary indices | Residue equation | New coordinates |
| ---: | --- | --- | ---: |
| 2 | none | | 0 |
| 3 | 0 | | 1 |
| 4 | 0 | | 1 |
| 5 | 0 to 2 | | 3 |
| 6 | 0 to 3 | | 4 |
| 7 | 0 to 5 | $R_7$ | 7 |
| 8 | 0 to 7 | $R_8$ | 9 |
| 9 | 0 to 11 | $R_9$ | 13 |

By [reflection, folding and lower cumulants](dimension.md#why-the-listed-probabilities-suffice), if all smaller laws match, $\Delta_n$ is palindromic about degree $\binom n2/2$ and divisible by $(1-z)^{2m}(1+z)^m$ for $m=\lfloor n/2\rfloor$. This proves sufficiency through six. At each of the last three sizes the ordinary equations then leave only

$$
c z^a (1-z)^{2m}(1+z)^m,\qquad
(n,a)=(7,6),(8,8),(9,12).
$$

At $\omega=e^{2\pi i/3}$ these evaluate to $27c,81c\omega^2,81c$ respectively. Since $\omega^2=-1-\omega$, the real coefficient of $1$ in the basis $(1,\omega)$ is $R_n/n!$. Each residue equation therefore forces $c=0$. The same argument for differences between two laws shows that, given the earlier coordinates, replacing the last low coefficient at each step by its residue coordinate is an invertible affine change. The full change is triangular with polynomial inverse.

For any permutation $\pi$, its probability multiplied by $n!$ is

$$
\mathbb E\prod_{i=1}^n \rho(U_i,V_{\pi(i)}),
$$

where $U$ and $V$ are two independent lists of uniform order statistics of size $n$. This follows by integrating over both increasing simplices and counting sample labellings. In the expansion in $\rho-1$, a term of degree $r$ specifies $r$ positions and their images. Every completion gives the same integral. Modulo three, all such completions are equidistributed for **every** choice of pins exactly when $n\ge 2r+3$, by [the general formula](pins.md#common-factors-and-uniform-residues). In particular $R_7,R_8$ vanish through degree two and $R_9$ through degree three. The checker also verifies these cancellations by deleting the first position recursively.

## 2. Separating the different orders

Let $L_a(u)=P_a(2u-1)$ for the Legendre polynomial $P_a$ and $E_{ab}=L_a(u)L_b(v)$. Use the family

$$
\begin{aligned}
X(x)&=\sum_{a=2,4,\ldots,12}\ \sum_{b=1,3,\ldots,11}x_{ab} E_{ab},\\
Y(y)&=y_1(E_{24}-E_{42})+y_2(E_{46}-E_{64}),\\
Z(c)&=\sum_{a,b\in\{2,4,6,8\},\,a\le b} c_{ab} E_{ab},\\
\rho&=1+t(X(x)+Y(y))+t^2 Z(c).
\end{aligned}
$$

All perturbations have zero marginals and even first degree. The 36 coefficients of $x$ are in row-major order starting at index zero. Fix the indices and values

$$
\begin{aligned}
&(5,16,17,21,22,27,28,29,34,35),\\
&(-1,-3,-2,-1,-1,1,3,3,-2,-1)/10.
\end{aligned}
$$

This leaves 26 free coordinates $u$ of $x$, ten parameters $c$ and two parameters $y$. Hereafter $u$ as a vector denotes only these free coordinates.

Every count probability is even in $X$ with $Y,Z$ present. Indeed reflection of the second coordinate reverses the count and negates $X$, and first-coordinate symmetry already gives the reversed law. At the uniform density the linear term in $Y$ is also zero since exchanging coordinates inverts the permutation, preserving its inversion count and negating $Y$.

Divide the ordinary rows by $t^2$, the residue rows at seven and eight by $t^3$, and the last residue row by $t^4$. By the cancellations all quotients are polynomials. At $t=0,y=0$, the first 35 rows and the last row become

$$
\widetilde Lc+G(x)=0,\qquad
\widetilde L=\begin{pmatrix}L\\0\end{pmatrix},\qquad
G(x)=(x^\top H_1x,\ldots,x^\top H_{35}x,F(x))^\top,
$$

where $F$ is the degree-four part of $R_9$ on $X$. These 36 rows have zero derivative in $y$ there, since the terms linear in $Y$ would have an odd number of $X$ factors. The other two rows at $t=0$ are cubic in $X+Y$ and vanish identically at $y=0$. Their $y$ derivative is the matrix

$$
A_{nj}(x)=x^\top C_{nj}x,\qquad n=7,8,\quad j=1,2.
$$

Thus the limiting Jacobian is block diagonal in $(c,u)$ and $y$. The [order-statistic calculation](simultaneous.md#4-reconstructing-the-matrices) gives $L,H_i,C_{nj}$ with these new mode lists. It sums one marked slot for $L$, two in increasing order for $H_i$, and those two plus a distinct prescribed $Y$ slot for each $C_{nj}$. The two signed terms of each $Y$ direction are combined. The largest total degree on one axis in these computations is $12+12+6=30$.

## 3. Computing the quartic

An ordered set of four marks in nine positions is encoded by five gap sizes $g=(g_1,\ldots,g_5)$, the numbers of unmarked positions before, between and after the marks. They sum to five. Use $h$ for the image gaps and write $p(i)$ for the index in increasing image order of the $i$th source mark. Let $K_p(g,h)$ be the sum of $w_{\operatorname{inv}\pi}$ over completions. This is the coefficient of $1$ in the cube-root evaluation of the matrix in [the pinning theorem](pins.md), with $\sigma=p^{-1}$.

For each fixed $p$ one can reduce the 126 gap patterns on each axis to five using two integer relations.

* A gap of length at least three gives zero. Reorder three consecutive unmarked positions. The six orders contribute equally to the three residue classes, since inversions with all outside positions are unchanged.
* For a mark $y$ and two free letters $x$, the sum of the three rows for consecutive substrings $xxy,xyx,yxx$ is zero with the surrounding word fixed. In this sum the mark can occupy any of the three positions, so the same six-order cancellation applies. Both relations hold for columns by passing to inverse permutations.

Replace $xxy$ by $-xyx-yxx$ until all gaps before marks are at most one. This terminates since each move decreases the gap vector lexicographically. The surviving vectors are $\beta_j=(1,1,1,1,2)-e_j$, $1\le j\le5$, with $e_j$ a coordinate vector. Write $d_j(g)$ for the integer reduction coefficients. This gives

$$
K_p(g,h)=\sum_{j,k}d_j(g)d_k(h)K_p(\beta_j,\beta_k).
$$

For a four-tuple of degrees $a$ let $M_g(a)$ be the mean product of the four indicated shifted Legendre polynomials on the marked uniform order statistics. The degree sets for $a$ and $b$ below are the respective six-element lists in $X$. Define

$$
\begin{aligned}
U_j(a)&=\sum_g d_j(g)M_g(a),\qquad V_k(b)=\sum_h d_k(h)M_h(b),\\
T_j(b)&=\sum_{p\in S_4,k}K_p(\beta_j,\beta_k)
 V_k(b_{p^{-1}(1)},\ldots,b_{p^{-1}(4)}),\\
F(x)&=\sum_{j,a,b} U_j(a)T_j(b)\prod_{i=1}^4 x_{a_i b_i}.
\end{aligned}
$$

Indeed the four source positions are selected once in increasing order. The vertical degrees must be read in increasing image order, which explains the inverse in $T$. There is no additional factorial.

The code stores $U,T$ multiplied by $z_0=57!/9!$. To compute a moment, integrate through the second mark from the left and through the third from the right, reflecting the latter pair. Reflection gives sign $+1$ since the two degrees have equal parity. If the divided-power coefficient lists of these primitives are $A_i,B_j$, then

$$
z_0 M_g=\sum_{i,j} A_i B_j\frac{57!}{(i+j+g_3)!}.
$$

The middle gap integrates the left primitive $g_3$ more times. Pairing it with the reflected derivative of the right primitive gives the formula by the beta integral. The maximum degree is $9+4\cdot12=57$. Four applications of the coefficient matrix contract the tensor, and reversing these operations gives the gradient by the product rule. Two exact checks show that even on this reflected family the new equation has both signs,

$$
F(E_{21}+E_{43})=-\frac{7227286587}{18891467049455},\qquad
F(E_{21}+E_{45})=\frac{1579438095723}{6827915947874450}.
$$

Here the argument of $F$ denotes the corresponding coefficient vector before fixing any coordinates.

## 4. A rational box with a regular zero

Let $x_0$ be the vector **NUM** divided by $10^{24}$ in the [checker](../scripts/verify_nine.py). Fix the stated ten coordinates and take a closed box of radius $r=10^{-14}$ in the infinity norm on the 26 free coordinates. Compute

$$
J=[\widetilde L\mid D_u G(x_0)],\qquad
J^{-1}=\begin{pmatrix}S\\B\end{pmatrix},
$$

where $S$ has ten rows. Exact rational elimination succeeds. Thus $S\widetilde L=I$, $B\widetilde L=0$ and $BD_uG(x_0)=I$. We seek a fixed point of $u\mapsto u-BG(x)$.

The tensors of Section 3, after dividing out their common denominator, obey $\|U\|_F<1$ and $\|T\|_F<2$ by summing squares over **all** indices including the gap index. Also $\|x\|_F\le\|x_0\|_F+6r<2$ throughout the box. To control the derivative of $F$, view it as a sum of pairings of $U_j$ with the images of $T_j$ under $x^{\otimes 4}$. Two differentiations replace two of the four factors in 12 ordered ways. By Cauchy–Schwarz and the product bound for the operator norm of a tensor product,

$$
\begin{aligned}
|D^2F(x)[v,w]|&\le12\|U\|_F\|T\|_F\|x\|_F^2\|v\|_F\|w\|_F\\
&\le3456\|v\|_\infty\|w\|_\infty.
\end{aligned}
$$

Here the infinity norms on coefficient vectors are entrywise maxima. Each vector reshaped as a six by six matrix has Frobenius norm at most six times this maximum. Integrating along a segment bounds the change of the quartic gradient in the dual norm by $3456r$.

The checker verifies these strict rational inequalities. The row and column indices of $B$ in this table start at one.

| Quantity | Upper bound |
| --- | ---: |
| $\lVert BG(x_0)\rVert_\infty$ | $10^{-23}$ |
| $2r\max_a\sum_{i,j\ {\rm free}}\lvert\sum_{b=1}^{35} B_{ab}(H_b)_{ij}\rvert$ | $10^{-10}$ |
| $3456r\max_a\lvert B_{a,36}\rvert$ | $2\cdot10^{-5}$ |
| $\lVert\,\lvert A(x_0)^{-1}\rvert\, e\rVert_\infty$ | $10^{-10}$ |

For the last row the absolute value on the matrix is entrywise, and

$$
e_n=\sum_{j=1}^2\left(
 2r\sum_{i\ {\rm free}}|(C_{nj}x_0)_i|
 +r^2\sum_{i,k\ {\rm free}}|(C_{nj})_{ik}|\right).
$$

The first bound is smaller than $r/2$. The sum of the next two bounds controls the induced infinity norm of $I-BD_uG(x)$ everywhere in the box and is less than $1/2$. The fixed point map is therefore a strict contraction of the box into itself. At its fixed point $x_*$ we have $BG(x_*)=0$ and $BD_uG(x_*)$ invertible. Taking $c_*=-SG(x_*)$ solves the 36 rows, since multiplication by $J^{-1}$ gives zero. The same multiplication makes their Jacobian block upper triangular with invertible diagonal blocks.

Each $e_n$ bounds the absolute row sum of $A(x)-A(x_0)$ throughout the box by expanding its quadratic entries. The final inequality therefore gives $\|A(x_0)^{-1}(A(x_*)-A(x_0))\|_\infty<1$ in induced matrix norm. This proves invertibility of the two remaining rows in their two variables. All 38 limiting equations have a regular zero at $(c_*,u_*,0)$.

## 5. Returning to exact laws

The real analytic implicit function theorem on the divided equations gives an analytic solution for all sufficiently small $t$. For $t\ne0$ the undivided equations also hold exactly. The density tends to $1$ in every fixed smooth norm, stays positive, and has coefficient $-t/10$ on $E_{2,11}$. Orthogonality proves nonuniformity. A product density with uniform marginals must be constant, so the associated metric cannot be flat everywhere.

For a fixed sufficiently small nonzero $t$, invertibility persists and the row scalings are nonzero. The inverse function theorem gives interiority at the flat vector in all 38 coordinates. Add any finitely many distinct modes with even first degree above twelve and positive second degree. By the implicit function theorem the same 38 parameters absorb all sufficiently small additions locally, and orthogonality distinguishes these densities. This proves the dimension assertion for the fiber.

## Reproduction and scope

Run the following in the repository root with Python 3.9 or newer and no third-party packages.

~~~sh
python3 -B scripts/verify_nine.py
python3 -B scripts/audit_coefficients.py
python3 -B scripts/audit_quartic.py
~~~

The first script checks the rational certificate. The second enumerates all permutations through nine and checks the ordinary and cubic matrices by a separate integration formula modulo $1\,000\,003$. The third enumerates all 120 completions for each of the $51^2\cdot24$ four-pin assignments with no gap exceeding two, without reducing to five gaps. At a fixed dense input it compares the value and all 36 derivatives modulo the same prime. These modular tests are implementation checks. The existence proof uses the rational inequalities and the analytic arguments above.

The [sharp discrepancy estimate](sharp-nine.md) uses this regular zero. Whether some finite cutoff forces independence, or a single nonuniform density can match every size, remains open in this study. Even constructions for each finite cutoff would require a separate argument to obtain a common nonuniform limit.
