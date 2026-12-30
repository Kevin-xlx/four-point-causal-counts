# How many independent inversion-count probabilities are there?

Let $(U,V)$ have a smooth positive density on the unit square, invariant under $U\mapsto1-U$. We may require both marginals to be uniform. For $n$ independent samples, let $I_n$ be the number of discordant pairs, or equivalently the inversion count of the $V$-ranks in increasing $U$-order. Write

$$
D_n=\binom n2,\qquad P_n(z)=\mathbb E[z^{I_n}],\qquad p_{n,k}=[z^k]P_n(z).
$$

We take $P_0=P_1=1$. In the [causal diamond](four-point.md), the number of comparable pairs is $D_n-I_n$.

**Theorem.** Fix a finite cutoff $N\ge 2$. Define

$$
s_{2m}=(m-1)^2,\qquad s_{2m+1}=m(m-1)+1\qquad(m\ge1).
$$

The probabilities

$$
\bigl(p_{n,k}: 2\le n\le N,\quad 0\le k<s_n\bigr)
$$

are algebraically independent over $\mathbb R$, and every other probability for these sample sizes is a polynomial in them. In fact their attainable vectors contain a nonempty open subset of $\mathbb R^{\sum_{n=2}^N s_n}$, even for smooth positive densities with uniform marginals arbitrarily close to the uniform density.

| Sample size $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| New coordinates $s_n$ | 0 | 1 | 1 | 3 | 4 | 7 | 9 | 13 | 16 |
| Cumulative dimension | 0 | 1 | 2 | 5 | 9 | 16 | 25 | 38 | 54 |

The dimension describes the full collection of attainable laws. Full rank somewhere need not place a given target in the interior. The [nine-point construction](nine-point.md) proves interiority at the flat vector through size nine within the reflected class. The first part of the proof alone suffices to check a proposed match to a target.

## Why the listed probabilities suffice

### Reflection and folding

Put $R=|2U-1|$. Conditional on $(R,V)$, the sign of $2U-1$ is fair. For a sample, condition on all the folded coordinates $(R_i,V_i)$ and index the points by increasing $R$. The signs remain independent. When the $j$th point is inserted in the list ordered by $U$, its sign puts it at the left or right end. If $a_j$ earlier points have larger $V$, the two possible increments to $I_n$ are $a_j$ and $j-1-a_j$. Thus the conditional probability generating polynomial is

$$
\prod_{j=1}^n\frac{z^{a_j}+z^{j-1-a_j}}2.
$$

Every even $j$ contributes a factor $1+z$, and every factor is symmetric under reversal of its coefficients with respect to degree $j-1$. Consequently

$$
(1+z)^{\lfloor n/2\rfloor}\mid P_n(z),
\qquad P_n(z)=z^{D_n}P_n(1/z).
$$

### Lower moments from smaller samples

For each $j\ge1$, the $j$th cumulant $\kappa_j(I_n)$ is a polynomial in $n$ of degree at most $j+1$.

To see this, let $X_e$ denote the discordance indicator of an unordered pair $e$ of sample labels. The joint cumulant of a list $Y_1,\ldots,Y_j$ is the coefficient of $t_1\cdots t_j$ in

$$
\log\mathbb E\exp\Bigl(\sum_{i=1}^j t_iY_i\Bigr).
$$

Expanding the series shows that this coefficient is multilinear in the list. If the list splits into two nonempty independent groups, the logarithm splits as a sum and the coefficient vanishes. Since $I_n=\sum_e X_e$, its $j$th cumulant is a sum of joint cumulants over ordered $j$-tuples of edges, with repetitions allowed. Disconnected edge supports give zero by independence on disjoint vertex sets. Each connected support has at most $j+1$ vertices. By exchangeability the total for tuples using exactly a given set of $h$ vertices depends only on $h$. The resulting sum is a linear combination of $\binom nh$ for $2\le h\le j+1$.

For $1\le j\le n-2$, the laws at sizes $0,1,\ldots,n-1$ therefore determine $\kappa_j(I_n)$ by interpolation. Exponentiating the cumulant series recovers the moments through order $n-2$. In particular, for two distributions agreeing at all smaller sample sizes, $H=P_n-\widetilde P_n$ has a zero of order at least $n-1$ at $1$, since the derivatives there are differences of factorial moments. A nonzero polynomial satisfying $H(z)=z^{D_n}H(1/z)$ has even vanishing order at $1$, as comparison of the first nonzero terms shows. Putting $m=\lfloor n/2\rfloor$, we get

$$
(1-z)^{2m}(1+z)^m\mid H(z).
$$

### Counting the remaining coefficients

Agreement of the first $s_n$ probabilities gives $z^{s_n}\mid H$ and, by symmetry, $\deg H\le D_n-s_n$ if $H$ is nonzero. But $2s_n+3m>D_n$ for both parities of $n$. These degree bounds force $H=0$.

Induction now proves sufficiency, starting with the fixed laws at sizes zero and one. The interpolation, cumulant and moment conversions are polynomial operations on the earlier coefficients. At each new size, impose symmetry, the zeros at $-1$, the known factorial moments through order $n-2$, and the first $s_n$ probabilities. This is a constant linear system with zero kernel by the argument above. Taking a fixed left inverse proves the stated polynomial reconstruction.

## Why the dimension is sharp

The rest of the proof constructs a family on which the selected probabilities have full differential rank. We first build signed linear combinations of finite orderings that isolate the new information at each size.

### Signed combinations of two orders

A configuration of $n$ distinct labels specifies their two strict orders by $R$ and $V$. Let $F(z)$ be the conditional polynomial given by the folding formula. For each $0\le k<s_n$ we will give a finite signed sum of configurations with two properties.

1. For every partition of the labels into at least two nonempty parts, the signed sum of any function of the two orders restricted separately to each part is zero. Such a function sees no comparisons between parts.
2. The signed sum of $F(z)$ has lowest nonzero power $z^k$.

**Odd size.** Let $n=2m+1$. Fix the $V$-order and vary the $R$-order. Use the signed words obtained by expanding the nested commutator

$$
B_1=x_1,\qquad B_j=[B_{j-1},x_j]\quad(2\le j\le n),\qquad [A,B]=AB-BA
$$

in the free associative algebra of words. Each word lists the labels in increasing $R$-order. Restricting a word separately to the parts of a partition is a multiplicative map into tuples of words with componentwise concatenation, extended linearly to formal sums. Letters in different parts commute after this map. At the first label outside the part containing label $1$, the commutator becomes zero and remains zero. Thus each tuple of restrictions has total signed weight zero, proving property 1.

To evaluate the signed sum of $F$, write $X\cdot T_{A,\epsilon}=XA+\epsilon AX$, with operator products acting from left to right. For a word of labels in $R$-order, start with the empty word $1$ and successively apply $T_{x_i,+1}/2$ in that order. This averages over all insertions at the two ends. The linear evaluation sending a word to $z$ raised to its inversion count in the fixed $V$-order gives precisely $F(z)$. Direct expansion gives

$$
[T_{A,\epsilon},T_{b,+1}]=T_{[A,b],-\epsilon}.
$$

For odd $n$ the nested commutator of these unscaled operators is $T_{B_n,+1}$. Acting on $1$ yields $2B_n$. If $a_j$ is the number of labels in $1,\ldots,j-1$ with larger $V$ than label $j$, appending $x_j$ adds $a_j$ inversions and prepending it adds $j-1-a_j$. The signed sum of the conditional polynomials is therefore

$$
2^{1-n}\prod_{j=2}^n\bigl(z^{a_j}-z^{j-1-a_j}\bigr).
$$

We can choose the $a_j$ independently in $0,\ldots,\lfloor(j-2)/2\rfloor$ by inserting each successive label at the prescribed $V$-rank. Each first exponent is strictly smaller than the second. The order of vanishing at zero is $\sum_j a_j$, attaining every integer from zero to $m(m-1)=s_n-1$.

**Even size.** Let $n=2m\ge4$. Use the odd construction on $n-1$ labels and place label $n$ last in $R$-order. In the fixed old $V$-order, choose an anchor with $a$ old labels above it, where $0\le a\le m-2$. Take the difference between inserting the new label immediately above and immediately below the anchor in $V$-order.

If a partition separates the new label from its anchor, the two insertions have identical restrictions and cancel. If they lie in the same part of a nontrivial partition, deleting the new label leaves a nontrivial partition of the old labels. For each of the insertions, the restricted orders are then determined by the old restrictions, so property 1 follows from the odd case. The last insertion multiplies the old signed polynomial by

$$
\frac{1-z}{2}\bigl(z^a-z^{n-2-a}\bigr).
$$

The lowest exponents now attain all values from zero to $(m-1)(m-2)+(m-2)=s_n-1$. There are no coordinates to construct at $n=2$.

### Turning the signed sums into one Jacobian

For each selected index $(n,k)$ make a separate group of $n$ labels carrying its signed sum. Add a single auxiliary label. Give each group its own interval on each of the $R$ and $V$ axes, disjoint from all other groups' intervals and from the auxiliary label's interval, with group order fixed. Inside each group, choose a configuration from its signed sum and place the labels on small rectangles whose projections on each axis are disjoint and ordered as prescribed. Each label carries a smooth probability density supported inside its rectangle. Give it a variable mass $w_i$, and unfold to $U=(1\pm R)/2$ by an independent fair sign.

Write $M=\sum_i w_i$ and $Q_{n,k}$ for the integral of the event $I_n=k$ against the $n$-fold product of this unnormalized measure, divided by $n!$. Thus $Q_{n,k}=M^np_{n,k}/n!$ for positive masses, with $p_{n,k}$ computed after normalization. Each $Q_{n,k}$ is a homogeneous polynomial of degree $n$. For any set of $n$ distinct labels, the coefficient of the product of their masses is exactly the conditional probability $[z^k]F(z)$ for their two orders. The factor $n!$ accounts for all assignments of the labels to sample positions.

Distinguish one label in each group and distinguish the auxiliary label as well. Take the square Jacobian of $M$ and the selected $Q_{n,k}$ with respect to the distinguished masses. In its determinant, take the coefficient of the monomial that uses each undistinguished mass exactly once and no distinguished mass. Finally sum this coefficient over all choices of configurations, weighting each choice by the product of the signed weights of its groups.

In every contributing determinant term, restoring the one differentiated mass to each row gives a partition of all labels into row sets. Each label occurs exactly once, each row contains exactly one distinguished label, and its size equals the degree of the original polynomial. The row for $M$ has size one. The squarefree coefficient formula above shows that each product of row coefficients depends on the orders inside a given group only through their restrictions to the row sets. The orders between groups are fixed. Property 1 therefore cancels every term that splits any group between rows.

In the surviving terms every group occupies one whole row, since each group has a distinguished label and each row admits only one. The auxiliary label occupies the row for $M$. Ordering rows and columns by sample size, the signed coefficient of the determinant is consequently, up to an overall sign, the product over $n$ of the determinants of the matrices

$$
\left([z^i]\,\text{signed sum of }F(z)\text{ for group }(n,k)\right)_{0\le i,k<s_n}.
$$

Property 2 makes each matrix triangular with nonzero diagonal. The product is nonzero. Some fixed choice of the configurations therefore has a Jacobian determinant that is a nonzero polynomial in the masses. It is nonzero at some point with all masses positive, since no nonzero real polynomial vanishes on an open orthant.

### Positive smooth densities and uniform marginals

At this point, fix the total mass and divide by it. The row for $M$ guarantees that on this level set the selected probabilities have full differential rank in the remaining distinguished directions. Let $f$ denote the resulting family of smooth densities, with its mass parameters implicit. Replace it by $(1-\lambda)+\lambda f$ for $0<\lambda<1$. This preserves the reflection symmetry and gives strict positivity. At the chosen parameter point the relevant Jacobian determinant is polynomial in $\lambda$ and nonzero at $1$, so it remains nonzero for arbitrarily small positive $\lambda$.

Applying the two marginal distribution functions to the two coordinates preserves both orders. The first marginal distribution function satisfies $G(1-u)=1-G(u)$, so the reflection symmetry survives. Smoothness and strict positivity give smooth invertible marginal changes of variables. As $\lambda$ tends to zero these changes tend smoothly to the identity and the resulting densities tend smoothly to the uniform density. The selected probabilities remain the same functions of the parameters. The inverse function theorem gives the asserted open sets, which proves algebraic independence.

## The unrestricted case

If the density may vary freely without reflection symmetry, the corresponding number of new independent coordinates is

$$
b_n=\binom{n-1}{2}+1.
$$

The cumulative dimension through size $N$ is $\binom N3+N-1$. For any finite $N$, the probabilities $p_{n,k}$ with $2\le n\le N$ and $0\le k<b_n$ are algebraically independent. Every other count probability up to size $N$ is a polynomial in these. The same open-set conclusion holds arbitrarily close to the uniform density with smooth positive densities and uniform marginals.

Indeed, the cumulant argument still gives $(1-z)^{n-1}\mid H$ when all smaller laws agree. Matching the first $b_n$ coefficients also gives $z^{b_n}\mid H$. Since $n-1+b_n=D_n+1$, we have $H=0$, and the constant linear system again gives polynomial reconstruction.

For sharpness we specify orders in $U$ and $V$ directly. Consider a path with labels $1,\ldots,n$. Require each edge $(i,i+1)$ to be an adjacent pair in the $U$-order for odd $i$, and in the $V$-order for even $i$. The pairs assigned to either axis are disjoint. Fix an initial configuration satisfying these requirements and use the alternating sum over all subsets of the $n-1$ swaps, with weight $(-1)^h$ for $h$ swaps.

Every nontrivial partition of the labels separates the endpoints of some path edge. Toggling its swap preserves all restricted orders within the parts and reverses the weight. This proves property 1. Each swap changes only the discordance of its own pair. If $k$ pairs outside the path are discordant, the signed sum of the generating polynomials is therefore

$$
\pm z^k(1-z)^{n-1}.
$$

All values $0\le k\le\binom{n-1}{2}$ occur. Inductively maintain that the last label is at an extreme of the axis on which it has no assigned pair. For two labels this is automatic. To pass from $n-1$ labels to $n$, put the new label just beyond that extreme on that axis. On the other axis put it at either extreme. The old pairs stay adjacent, and the new label satisfies the inductive requirement. The $n-2$ new pairs outside the path are all concordant or all discordant according to the second choice. Thus we obtain the previous interval of values and its translate by $n-2$. They touch or overlap since $\binom{n-2}{2}+1\ge n-2$ for $n\ge3$. This establishes property 2 for every required index.

Use these signed sums in the same Jacobian construction, placing the rectangles directly in $(U,V)$ and omitting the random signs. For distinct labels the conditional generating polynomial is now the monomial of their inversion count. Both cancellation and triangularity hold as before. Adding a small uniform background, varying the mixture down to arbitrarily small positive weights on the constructed family, and transforming the marginals completes the proof.

## Checks and context

Run **python3 scripts/verify_dimension.py** to test the two signed constructions on every index through size seven. This checks their lowest powers by enumeration and their cancellation on every bipartition. A partition into more parts refines a bipartition. The proof above gives the result for every finite cutoff.

For comparison, [The dimension of the feasible region of pattern densities](https://www.journals.muni.cz/eurocomb/article/view/35599) studies the full pattern vector via Lyndon permutations. Here the entries sum all patterns with a common inversion number. The dimension of an image under that projection needs a separate argument.
