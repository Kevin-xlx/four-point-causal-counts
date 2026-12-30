# Five-point causal counts do not detect flatness either

There are smooth curved metrics on a two-dimensional causal diamond whose count of comparable pairs among five independent volume samples has exactly the flat distribution. The construction here matches five-point counts. The [four-point construction](four-point.md) is a separate family.

## Density and four conditions

In the same null coordinates and shifted Legendre notation as the [four-point note](four-point.md), take

$$
\begin{aligned}
\rho(u,v)={}&1+xL_2(u)L_2(v)+yL_2(u)L_4(v)+zL_4(u)L_4(v)\\
&+L_6(u)\bigl(tL_1(v)+hL_3(v)\bigr).
\end{aligned}
$$

Small real parameters give a positive density with uniform marginals. With five samples, the inversion count $I$ ranges from 0 to 10, and the comparable-pair count is $10-I$. Write $p_k=\Pr(I=k)$ and $p_k^*$ for the value at the flat density. Reflection of $u$ gives $p_k=p_{10-k}$. Also, the matrix $[\rho(u_i,v_j)]_{i,j=1}^5$ has rank at most four by separation in the four $u$ modes $1,L_2,L_4,L_6$. The determinant identity in the four-point note gives $\sum_{k\text{ even}}p_k=\sum_{k\text{ odd}}p_k=1/2$.

Set $\delta_k=p_k-p_k^*$. It suffices to make $\delta_0,\delta_1,\delta_4$ and $C=\delta_1-\delta_2+\delta_3$ vanish. Indeed, the even probabilities give $\delta_0+\delta_2+\delta_4=0$, then $C=0$ implies $\delta_3=0$, and the odd probabilities give $2(\delta_1+\delta_3)+\delta_5=0$. Reflection supplies the other five equations.

## Exact derivatives

The ordered-simplex formula from the four-point note applies with $5$ coordinates and the factor $5!$. At the flat parameters, the Jacobian of $(p_0,p_1,p_4)$ in $(x,y,z)$ is

$$
M=\begin{pmatrix}
1/420 & 0 & 1/27216\\
3/490 & -1/10584 & 1/63504\\
-2/245 & -1/10584 & 5/95256
\end{pmatrix},
\qquad
\det M=-1/17283248640 .
$$

Differentiating in $t$ or $h$ gives zero for every $p_k$. The gradient of $C$ also vanishes in the three directions $(x,y,z)$. Its degree-two part on $x=y=z=0$ is

$$
\frac{67}{134774640}(-44t^2-33th+36h^2).
$$

Run **python3 scripts/verify_five.py** to check these coefficients, the flat distribution and the count identities through degree two using exact rational arithmetic. The reflection and determinant arguments prove the count identities in every degree.

## An analytic branch of curved examples

Substitute $(x,y,z)=t^2(a,b,c)$ and $h=tq$. Divide each of the four equations by $t^2$. The resulting polynomials extend to $t=0$ because the constants and terms linear in $t,h$ vanish. At $t=0$ the last equation is proportional to $36q^2-33q-44=0$. Choose the positive root $q_0=(33+\sqrt{7425})/72$. With $q=q_0$, the first three equations at $t=0$ are linear in $(a,b,c)$ with coefficient matrix $M$, so they determine a unique base point.

The Jacobian of the four divided equations in $(a,b,c,q)$ at this point is block triangular. Its diagonal blocks are $M$ and the nonzero derivative of the last equation in $q$, since $q_0$ is a simple root. The analytic implicit function theorem gives a solution branch for all sufficiently small $t$. Thus every inversion count, and hence every comparable-pair count, has the flat probability exactly.

The curvature is nonzero along this branch for sufficiently small nonzero $t$. In fact,

$$
\partial_u\partial_v\log \rho
=tL'_6(u)\bigl(2+q_0 L'_3(v)\bigr)+O(t^2).
$$

The coefficient of $t$ is nonzero at some interior $(u,v)$ because $L_6$ is nonconstant and $L'_3$ is nonconstant with $q_0\ne0$.

## Relation to earlier work

- [Roy, Sinha, and Surya](https://arxiv.org/abs/1212.0631) study expected chain abundances, with curvature corrections for small causal diamonds. A chain abundance records a specified pattern. The present probability law records only the number of comparable pairs in a single fixed diamond.
- [Král’ and Pikhurko](https://arxiv.org/abs/1205.3074) show that full four-point permutation probabilities determine the uniform permuton. [Chan et al.](https://arxiv.org/abs/1909.11027) identify a sufficient four-point sum that is also a function of the unlabelled order. The five-point count merges permutations by inversion number.
- [Desai](https://doi.org/10.5281/zenodo.25521089) reports that four sampled vertices fail to distinguish the uniform permutation graphon within the class of general graphons. The abstract's example has induced five-cycles. Inversion and comparability graphs from points with two coordinate rankings are permutation graphs, and an induced five-cycle is not a permutation graph. The preprint's statistic is the full undirected graph law, while its class is broader than the smooth two-coordinate densities here. This comparison is based on the publicly accessible abstract.
- [Spacetime reconstruction by order and number](https://arxiv.org/abs/2507.01907) proves reconstruction from the laws of the full sampled chronological adjacency matrices in its smooth setting. The present construction concerns a fixed sample size and the count alone.

Searches in arXiv, OpenAlex, Crossref, and DataCite located the related results above. No matching smooth construction for the exact four- or five-point count law was found in the material reviewed. This is a limited literature check, and priority remains open.
