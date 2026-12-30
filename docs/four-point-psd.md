# Four-point inversion counts bound the distance from independence for PSD copulas

[Lean theorem](../PSD-copula-four/FourPointPSD.lean) · [Reproduction and scope](../PSD-copula-four/README.md) · [Three-point bound](three-point.md)

Let $(U,V)$ have uniform marginals on the unit interval and joint CDF $C$. Assume that interchanging the coordinates preserves the law and that
$\operatorname{Cov}(f(U),f(V))\ge0$
for every bounded measurable real $f$. Equivalently, the conditional Markov operator is self-adjoint and positive semidefinite (PSD). Centering a test function gives the covariance formulation, and truncation extends it to square-integrable functions. No density assumption is required.

Take four independent observations from this common law. Sort by the first coordinate and count inversions of the second ranks. Let $p_k=\Pr(I_4=k)$ and let $p^*=(1,3,5,6,5,3,1)/24$ be the uniform-permutation law. Define
$$
 E=\int_0^1\int_0^1 (C(x,y)-xy)^2\,dy\,dx,\qquad
 \delta=\frac12\sum_{k=0}^6|p_k-p_k^*|.
$$

**Theorem.** Under these assumptions,
$$
 \boxed{16E\le\delta.}
$$
Only the population law of the four-point count is needed. In particular if the seven probabilities agree with $p^*$, then $E=0$ and continuity gives $C(x,y)=xy$ everywhere. The coefficient 16 is a guaranteed bound. No optimality is claimed.

## Proof by counting pairs of edges

Let $D_{ij}$ be the indicator that labels $i,j$ disagree in coordinate order. There are almost surely no ties, so $I_n=\sum_{i<j}D_{ij}$. Put $r=\mathbb E D_{12}$ and $\tau=1-2r=1-\mathbb E I_4/3$. The indicators for disjoint pairs of labels are independent. Two distinct edges sharing a label have a common covariance $c$ by exchangeability of the sample labels.

There are three unordered overlapping pairs of edges in a triangle and twelve on four labels. Writing $v=r(1-r)$, we have
$$
 \operatorname{Var} I_3=3v+6c,\quad
 \operatorname{Var} I_4=6v+24c,\quad
 \operatorname{Var} I_3=\tfrac14\operatorname{Var} I_4+\tfrac32v.
$$
Define the excess second moment about the flat center by $\Delta=\mathbb E[(I_4-3)^2]-13/6$. The constant $13/6$ is the second moment about 3 under $p^*$. The square $(I_3-3/2)^2$ is $9/4$ on the two monotone orders and $1/4$ otherwise. Since $\mathbb E I_3=3r$ and $\mathbb E I_4=6r$, the variance identity gives
$$
 \frac{\Pr(I_3\in\{0,3\})}{2}-\frac16
   =\frac{\Delta}{16}-\frac{3\tau^2}{32}.
$$
This recovers the needed three-point information from four-point moments alone. The [sharp three-point inequality](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/sharp18-v1) bounds the left side below by $9E$.

Finally $0\le(k-3)^2\le9$ and $\sum_k(p_k-p_k^*)=0$. Subtracting the midpoint of that score range gives
$$
 |\Delta|=\left|\sum_{k=0}^6\left((k-3)^2-\tfrac92\right)(p_k-p_k^*)\right|
 \le9\delta.
$$
Thus $9E\le\Delta/16\le9\delta/16$, as claimed.

## Scope and context

The theorem `FourPointProduct.psd_four_iid_stability` uses the actual fourfold product probability and the CDF integral. Its rank interpretation and the absence of ties are verified in [FourPointPSD.lean](../PSD-copula-four/FourPointPSD.lean). The formal statement takes coordinates in $[0,1)$ and uses a strict CDF. Uniform marginals make the boundary differences null.

This is a quantitative corollary of [the earlier PSD result](three-point.md). The dependence condition is classical, as discussed by [Shaked](https://doi.org/10.1007/BF02480266) and [Janic-Wróblewska, Kallenberg and Ledwina](https://doi.org/10.1016/j.insmatheco.2004.03.001). The squared CDF discrepancy is the unscaled [Blum–Kiefer–Rosenblatt functional](https://doi.org/10.1214/aoms/1177705055). The [unrestricted nine-point examples](nine-point.md) lie outside this class. The separate negative-sign scalar lemma in the source bundle does not certify a four-sample theorem for negative semidefinite dependence. This AI-assisted note has not been peer reviewed. Priority is unconfirmed.
