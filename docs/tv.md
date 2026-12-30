# Sharp comparison with the full rank laws

For a permuton $\mu$, let $d$ denote its largest absolute rectangle discrepancy and $V_n$ the total variation distance of its sampled rank permutation on $n$ points from the uniform distribution on $S_n$. Thus $V_n$ is the largest absolute probability difference over all events in $S_n$. Put

$$
\varphi(d)=\frac{d^3}{\log^2(e/d)}\qquad(0<d\le1).
$$

**Theorem.** There are absolute constants $c,C>0$ with the following properties.

* Every permuton of discrepancy $d>0$ satisfies $V_n\ge c\varphi(d)$ for every $n\ge4$.
* For every sufficiently small prescribed $d>0$ there is a smooth permuton density between $1/2$ and $3/2$ of discrepancy exactly $d$ satisfying $V_n\le C n^5\varphi(d)$ for **all** $n\ge 2$ simultaneously.

Thus for each fixed $n\ge4$ the smallest possible distance has order $\varphi(d)$, and so does the smallest possible value of $\sum_{n\ge2}2^{-n}V_n$. We make no claim of optimality for the dependence on $n$.

For precision, the minima here are over all permutons of discrepancy $d$. This class is compact in the weak topology. Indeed, limits preserve the marginals and the joint distribution functions converge uniformly by pointwise convergence and the common coordinate Lipschitz bound. Consequently the rectangle discrepancy is continuous. Each $V_n$ is continuous since rank ties have probability zero, and the weighted series converges uniformly.

This comparison uses the [sum of squares and localized perturbations](sharp.md). It requires no count-matching hypothesis or regular-zero certificate.

## Lower bound

A uniform random four-subset of the sampled permutation induces the four-point rank law. Such restriction contracts total variation and takes the uniform law to the uniform law. Therefore

$$
V_n\ge V_4\ge F-1/3\ge72R\ge c\varphi(d)
$$

by the eight-pattern event $F$ and the rectangle estimate in [the preceding note](sharp.md).

## One family for all sample sizes

Use $1+u f_m$, $0\le u\le1$, with the smooth perturbations and $h=2^{-m-4}$ from that note. We only need the central plateau and vanishing integral of $g$ here. At $u=1$ the discrepancy lies between $\varepsilon mh$ and a constant times $mh$, and it scales linearly with $u$. Given $d$ small, choose the largest $m$ with $\varepsilon mh\ge d$ and scale $u$ to give exactly $d$. Then $d\asymp mh$, so $mh^3\asymp\varphi(d)$.

Fix an arbitrary event in $S_n$. Expand its probability using the product of the $n$ densities. The term with no perturbation factors is the uniform probability. Terms with $p\ge1$ perturbation factors have multiplicity $\binom np$ by exchangeability. For each term fix these $p$ marked points and let $H$ denote the conditional event probability when the remaining $n-p$ points are uniform.

On each fixed ordering of the marked coordinates in either axis, every derivative of $H$ of order $k$ in the marked coordinates is bounded by $(2n)^k$. Indeed, in each axis the numbers of unmarked points falling in the gaps between successive marks, including both end gaps, have a multinomial law with probabilities the gap lengths. The two axes are independent. Conditional on these counts, the permutations of the unmarked labels on each axis are uniform. Thus $H$ is an average of coefficients in $[0,1]$ against the two multinomial laws. Differentiating in a marked coordinate increases one gap and decreases its neighbor. In the multinomial formula this removes one trial and takes the difference of two coefficients with the removed trial assigned to the two neighboring gaps, multiplied by the number of trials. Iteration proves the bound, including at the boundary of each ordering by polynomial extension.

**One mark.** Integration by parts turns $\int f_m H$ into $\int D_m H_{xy}$. For each product bump of radii $r,s$ and center $(x_0,y_0)$, use its zero line means to replace $H_{xy}(x,y)$ by

$$
H_{xy}(x,y)-H_{xy}(x_0,y)-H_{xy}(x,y_0)+H_{xy}(x_0,y_0).
$$

This is bounded by $(2n)^4rs$. Each bump of $D_m$ has $L^1$ norm $O(h^2)$ and $rs=h$. Including the $n$ possible marks gives $O(n^5mh^3)$.

**Two or three marks.** Split into orderings of the marks and fix scales and centers as in the ordered-integral estimate in [the preceding note](sharp.md). In each axis choose the smallest radius and group all factors with that radius and center. Their ordered integral against a constant vanishes. In the horizontal group replace all selected arguments by their common center, an operation denoted by $T_x$. Define $T_y$ in the same manner for the vertical group. The replacement points may lie on the boundary of the ordering, where we use the same polynomial extension. For clarity, the grouped arguments fill their entire ordered simplex in the corresponding bump interval whenever their ordering is feasible, since every ungrouped derivative in that axis is supported outside the interval. Replacing them by the center therefore makes the integral over that group zero, including when arguments on the other axis have already been replaced. The two cancellations allow us to integrate $(1-T_x)(1-T_y)H$ instead of $H$. The straight segments to the centers stay in the closures of the respective orderings. Applying the mixed derivative bound along these segments gives

$$
|(1-T_x)(1-T_y)H|\le p^2(2n)^2 r_*s_*,
$$

where $r_*,s_*$ are the smallest radii in the two axes. Summing the scale assignments uses $r_*s_*=h2^{-b}$ for spread $b$ and at most $m(b+1)^p$ assignments per spread. Each rescaled derivative has bounded $L^1$ norm. Including the $p$ factors $\varepsilon h$, the bounded number of orderings and centers, and the choices of marked points gives $O(n^{p+2}mh^{p+1})$. For $p=2,3$ this is $O(n^5mh^3)$.

**Remaining terms.** Write $a=C_1mh$ for a bound on $\|f_m\|_1$. When $na\le1$, the total contribution of $p\ge4$ in absolute value is at most

$$
\sum_{p=4}^n\binom np a^p\le e(na)^4=O(n^4mh^3)
$$

since $m^3h$ is bounded. When $na>1$, the entire total variation is at most $1<(na)^4=O(n^4mh^3)$. This proves the bound uniformly over events and sample sizes. For the weighted sum, the $n=4$ term gives the lower bound and $\sum_{n\ge2}2^{-n}n^5<\infty$ gives the upper bound with the same density for every term.
