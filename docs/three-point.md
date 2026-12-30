# Three points detect independence under positive definite dependence

Let $(U,V)$ have uniform marginals on $[0,1]$. Take three independent copies, order them by $U$, and read their $V$-ranks. Write $I_3$ for the number of inversions. The event $I_3\in\{0,3\}$ says that the two orders agree or are exact reversals. Its probability is $1/3$ at independence.

Assume **positive definite dependence** (PDD) in the following sense. The distribution $\mu$ of $(U,V)$ is invariant under interchanging the two coordinates and
$$
 \operatorname{Cov}(h(U),h(V))\ge0
 \quad\text{for every real }h\in L^2[0,1].
$$
Equivalently, the conditional Markov operator $P$, defined by $\langle f,Pg\rangle=\mathbb E[f(U)g(V)]$, is self-adjoint and positive semidefinite. Indeed $P$ fixes constants and preserves their orthogonal complement. Thus $Q=P-J$ is positive semidefinite as well, where $J$ is projection onto constants. A mixture in which the two coordinates are conditionally independent and identically distributed given a latent variable satisfies the hypothesis by the law of total covariance.

**Theorem.** Write $C(x,y)=\Pr(U\le x,V\le y)$. Under PDD,
$$
 \boxed{\displaystyle
 \Pr(I_3\in\{0,3\})-\frac13
 \ \ge\ 18\int_{[0,1]^2}\big(C(x,y)-xy\big)^2\,dx\,dy .}
$$
The constant 18 is optimal. In particular the combined probability alone detects independence. Two points do not suffice. Neither the theorem nor the proof requires a density.

The [nine-point examples](nine-point.md) have no PDD assumption. They match all separate count probabilities through nine and therefore lie outside this class. The unrestricted question at all sample sizes remains open here.

## Proof

### An identity for the middle point

Use $X=x-1/2$, $Y=y-1/2$, $D=C-xy$, and write $\lambda$ for uniform area on the square. Put
$$
 A=\int XYD\,d\lambda,\quad B=\int XYD\,d(\mu-\lambda),\qquad
 E=\int D^2\,d\lambda,\quad W=\int D^2\,d\mu .
$$

For two sampled points put $K_{ij}=\operatorname{sgn}((U_i-U_j)(V_i-V_j))$. There are almost surely no ties. Conditional on a point $(x,y)$, its expected sign with an independent point is
$$
 1-2x-2y+4C(x,y)=4(XY+D(x,y)).
$$
The product of two signs sharing that point has conditional expectation equal to the square of this expression. On the other hand $K_{12}+K_{13}+K_{23}=3-2I_3$, whose square is nine on the two extreme orders and one otherwise. Taking expectations gives
$$
 \Pr(I_3\in\{0,3\})=\frac14+12\int(XY+D)^2\,d\mu .
$$
For any twice continuously differentiable $f$, Fubini and the zero marginals of $\mu-\lambda$ give
$\int f\,d(\mu-\lambda)=\int f_{xy}D\,d\lambda$.
Apply this to $X^2Y^2$, whose mixed derivative is $4XY$. Since $\int X^2Y^2\,d\lambda=1/144$, we obtain
$$
 \Pr(I_3\in\{0,3\})-\frac13=12(6A+2B+W).                         \tag{1}
$$
This identity has used no positivity assumption.

### A finite Gram representation

First suppose the probability is uniform within every cell of an $m$ by $m$ equal grid. Write $I_i$ for its successive intervals. The matrix
$$
 \big(m^2\mu(I_i\times I_j)-1\big)_{ij}
$$
is positive semidefinite by testing $Q$ on the interval indicators. Take vectors with this Gram matrix, and set $v(x)$ equal to vector $i$ on $I_i$. The row sums vanish, so the squared norm of the sum of the vectors is zero. In particular $\int v=0$. Set $F(x)=\int_0^x v(s)\,ds$. Then
$$
 \frac{d\mu}{d\lambda}(x,y)=1+\langle v(x),v(y)\rangle,
 \qquad D(x,y)=\langle F(x),F(y)\rangle,\qquad F(0)=F(1)=0.
$$

Define matrices $S=\int F\otimes F$ and $M=\int X F\otimes v$. Factoring the integrals on the two axes gives
$$
 \begin{aligned}
 A&=\left\|\int XF\right\|^2,&
 E&=\|S\|^2,\\
 B&=\|M\|^2,&
 W-E&=\left\|\int F\otimes F\otimes v\right\|^2.
 \end{aligned}
$$
The norms square and sum all entries. Integration of $(X F\otimes F)'$ gives $M+M^\top=-S$. Symmetric and antisymmetric matrices are orthogonal, so $B\ge E/4$. We also have $A\ge0$ and $W\ge E$. Inserting the three estimates in (1) yields $12(E/2+E)=18E$.

### Passage to all copulas in the class

For arbitrary $\mu$ satisfying the hypothesis, redistribute its mass uniformly within each grid cell. This keeps both marginals uniform and gives exactly the Gram matrix above, still positive semidefinite. Couple each redistributed point to the original point in its cell. Each coordinate moves by at most $1/m$. The two coordinate orders of a fixed finite sample stabilize almost surely because all gaps between distinct coordinates are positive almost surely. Thus the extreme probabilities converge.

The grid copulas agree with $C$ at grid vertices. All copula functions are 1-Lipschitz in the sum of the coordinate distances, by uniform marginals. Hence the convergence is uniform, and $E$ converges too. This proves the inequality. If the probability is $1/3$, then $E=0$ and continuity gives $C(x,y)=xy$ everywhere. Conversely independence makes all six permutations equally likely.

## Equality and the smallest sample size

Write $L_k(x)=P_k(2x-1)$ for shifted Legendre polynomials. Take
$$
 h=L_4=70x^4-140x^3+90x^2-20x+1,\qquad
 \rho(x,y)=1+\epsilon h(x)h(y),\qquad 0<\epsilon<1.
$$
The density is positive since $|h|\le1$, has uniform marginals, and has $Q=\epsilon h\otimes h\ge0$. Set $H(x)=\int_0^x h$. The finite Gram calculation applies directly with scalar feature $\sqrt\epsilon\,h$ since it only needs the displayed integral identities. We have $A=0$ by orthogonality of $h$ to quadratics, $B=E/4$ because the antisymmetric part of a scalar is zero, and $W=E$ since $\int H^2h=0$. In detail,
$$
 H=(L_5-L_3)/18,\qquad \int H^2=1/1386,\qquad
 E=\epsilon^2/1386^2>0 .
$$
This proves equality with nonzero discrepancy. The same example is invariant under reflection of the first coordinate, which complements the inversion count. Its two-point law is exactly flat. Thus three is the smallest forcing sample size in this class.

## Why symmetry alone is insufficient

A change of sign on the centered operator allows cancellation in (1). For a real mean-zero function $h$, use $\rho=1+\gamma h(x)h(y)$, $H(x)=\int_0^x h$, $a=\int H^2$ and $b=\int(2x-1)H(x)\,dx$. Directly,
$$
 A=\gamma b^2/4,\qquad B=\gamma^2a^2/4,\qquad W=E=\gamma^2a^2 .
$$
Here $\int X H h=-a/2$ and $\int H^2h=0$ by integration by parts. The excess in (1) is exactly $18(\gamma b^2+\gamma^2a^2)$.

Choose $L_2(x)=6x^2-6x+1$ and
$$
 h=L_4+\frac{L_2}{1000},\quad
 H=\frac{L_5-L_3}{18}+\frac{L_3-L_1}{10000}.
$$
Orthogonality gives
$$
 a=\frac{79191}{110000000},\qquad b=-\frac1{30000},\qquad
 \gamma=-\frac{b^2}{a^2}=-\frac{121000000}{56440930329}.
$$
Since $|h|\le1.001$, this is a strictly positive polynomial density. Its centered operator $Q$ is negative semidefinite. The full Markov operator still fixes constants. The density is symmetric under coordinate exchange and under reflection in either axis. Its two-point law is flat, and the excess in (1) vanishes. Reflection now gives the entire three-point law $(1,2,2,1)/6$. This supplies an exact contrast to the PDD theorem.

## Context and checks

The dependence class is classical. [Shaked (1979)](https://doi.org/10.1007/BF02480266) studies positive definite dependence for interchangeable pairs. [Janic-Wróblewska, Kallenberg and Ledwina (2004)](https://doi.org/10.1016/j.insmatheco.2004.03.001) discuss the same-function covariance criterion and rank tests. The unscaled squared CDF discrepancy $E$ is the classical [Blum–Kiefer–Rosenblatt functional](https://doi.org/10.1214/aoms/1177705055). Even the non-strict comparison with $1/3$ follows directly from positivity by taking tensor powers of the Markov operator. The quantitative statement here concerns the optimal factor 18 and a nontrivial equality family. A targeted literature check did not establish priority. This is an AI-assisted research note without independent human peer review.

## Lean verification

The [source and reproduction instructions](../PSD-copula-sharp18/README.md) accompany the [build log](../PSD-copula-sharp18/verification.log). The theorem `PSDWedge.sharp18_inversion_count3` in [InversionCount.lean](../PSD-copula-sharp18/InversionCount.lean) is the inequality for a threefold iid sample and the actual double integral of the squared CDF discrepancy. Its proof uses the [iid rank theorem](../PSD-copula-sharp18/IIDRank.lean). The formal argument goes through a signed comparison statistic and finite Gram matrices. The middle-point calculation above is a separate short proof.

The formal statement represents coordinates in $[0,1)$ and uses a strict CDF. Uniform marginals make endpoint and tie differences null. It assumes symmetry on measurable rectangles and nonnegativity of $\mathbb E[f(U)f(V)]$ for bounded measurable real $f$. Centering $f$ gives the covariance condition. Truncation and Cauchy–Schwarz extend the test from bounded functions to $L^2$.

[SharpnessReal.lean](../PSD-copula-sharp18/SharpnessReal.lean) verifies the real integral identities for the $L_4$ example at $\epsilon=1/2$, its nonzero discrepancy, and the negative example's signed comparison moment. Constructing the two example measures and connecting all their probabilities to those expressions are mathematical steps in this note. Those steps are outside the formal example checks.
