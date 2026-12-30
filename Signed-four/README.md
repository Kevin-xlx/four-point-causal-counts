# Signed four-point rank stability

For four independent draws of a pair (X,Y), count the discordant unordered pairs among the six comparisons. Write p for the law of this inversion count on 0 through 6. Define

- δ = ½ Σₖ |pₖ − qₖ|, where q = (1,3,5,6,5,3,1)/24 is the independent-coordinate law.
- E = ∫₀¹ ∫₀¹ (C(x,y) − xy)² dy dx, where C(x,y) = Pr(X < x, Y < y).

**Theorem.** On an arbitrary probability space let X and Y be measurable, pointwise in [0,1), with uniform marginals and a joint law invariant under exchanging the coordinates. Suppose one of the following conditions holds for every bounded measurable real function f, with the same choice of sign for all f.

- Positive branch (PSD) — 𝔼[f(X)f(Y)] ≥ 0.
- Negative branch (centered NSD) — 𝔼[f(X)f(Y)] ≤ 𝔼[f(X)]².

Then **9E ≤ δ**. The [positive branch](../four-point-psd.md) retains **16E ≤ δ**. No joint density is required. Uniform marginals exclude ties between independent draws on each axis. The negative condition concerns covariance on centered functions. The result controls the population law under the stated sign and symmetry hypotheses.

## Proof and verification

The proof uses moments and endpoint probabilities of the seven-bin law. On the negative branch a centered covariance estimate combines with two bounds for the marginal profile and a finite Gram inequality. The grid proof distinguishes corner energy from interpolated energy. Errors of 8/m for corner energy and 4/m for the mixed integral give a combined 24/m. Choosing m = 2n gives 12/n before taking the limit.

[Complete Lean sources and build log](SignedFour-Lean-verified.zip) · [Release](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/signed9-v1)

SHA256 `d3727f8d4d7c79910f53a57dafdd177076dfd7cae35f2ab2ace5737fe8966b3d`

The archive contains 45 Lean modules. Extract into an empty directory, follow the included README to populate the Mathlib cache, then run `bash "$SOURCE/verify.sh" "$MATHLIB"` with absolute paths to the extracted directory and pinned Mathlib checkout. Use Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The fresh build recorded 133 axiom inventories using only propext, Classical.choice and Quot.sound.

In `SignedTerminal.lean`, the namespace `SignedFour.Bridge` contains `grid_actual`, `nsd_four_iid_stability`, `signed_four_iid_stability` and the explicit four-draw rank theorem `signed_four_rank_stability`. The rank theorem has no auxiliary grid or moment assumptions.

## Related work

[Shaked](https://doi.org/10.1007/BF02480266) provides background on dependence for interchangeable variables. [Bergsma and Dassios](https://arxiv.org/abs/1007.4259) use a four-observation sign covariance. [Chan et al.](https://arxiv.org/abs/1909.11027) and [Crudele, Dukes and Noel](https://arxiv.org/abs/2303.04776) study forcing with pattern information that can distinguish equal inversion counts. [Cooley, Kang and Pikhurko](https://arxiv.org/abs/2103.09114) study edge-count laws for graphons. [Drnovšek et al.](https://arxiv.org/abs/2610.13846) examine Markov products and copula diagonals.

A focused search found no exact match for the quantitative seven-bin statement. Priority and optimality of the constants remain open.
