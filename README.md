# Inversion counts and independence

[中文版](README.zh-CN.md) · [Nine-point construction](docs/nine-point.md) · [Signed stability](Signed-four/README.md) · [Releases](https://github.com/Kevin-xlx/four-point-causal-counts/releases)

Draw independent pairs from a common distribution with uniform marginals. Sort by the first coordinate and count inversions in the ranks of the second. How much can the distribution of that single count reveal about dependence?

**Without a sign restriction, counts through nine can miss dependence.** One smooth, strictly positive, nonuniform density matches the independent count law at every sample size from 2 to 9. These are separate population distributions. In a two-dimensional causal diamond, the number of comparable pairs is the total number of pairs minus the inversion count. The [original geometric example](docs/four-point.md#the-original-four-point-example) explains the connection.

**With symmetry and a fixed covariance sign, four points suffice.** The seven probabilities of the four-point inversion count control the squared distance between the joint CDF and independence. The sign must hold for every bounded measurable real test function applied to both coordinates. The joint distribution must be invariant under exchanging coordinates. No joint density is required.

## Lean-verified results

Write $E=\int_{[0,1]^2}(C(x,y)-xy)^2\,dx\,dy$. Let $\delta$ be half the sum of the absolute differences between the four-point count probabilities and $(1,3,5,6,5,3,1)/24$.

| Release | Assumptions and conclusion | Read and reproduce |
| --- | --- | --- |
| [signed9-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/signed9-v1) | Symmetry and either fixed covariance sign imply $9E\le\delta$. | [Statement](Signed-four/README.md) · [Rank theorem](Signed-four/SignedTerminal.lean) · [45-module archive](Signed-four/SignedFour-Lean-verified.zip) |
| [psd16-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/psd16-v1) | Under symmetry and nonnegative covariance, $16E\le\delta$. | [Proof](docs/four-point-psd.md) · [Lean](PSD-copula-four/README.md) |
| [sharp18-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/sharp18-v1) | Under the same positive sign and symmetry, the probability of a monotone triple is at least $1/3+18E$. | [Proof and sharpness examples](docs/three-point.md) · [Lean](PSD-copula-sharp18/README.md) |

The signed result includes the full negative branch for centered covariance. The earlier PSD release covers only a scalar step on that branch. The three-point inequality is formalized, with example constructions discussed separately. No optimality claim is made for the four-point constants.

## Research notes and certificates

| Topic | Notes | Checks |
| --- | --- | --- |
| Counterexamples | [Four](docs/four-point.md#the-original-four-point-example) · [Five](docs/five-point.md) · [Eight](docs/simultaneous.md) · [Nine](docs/nine-point.md) | [Rational certificate](scripts/verify_nine.py) · [Coefficient audit](scripts/audit_coefficients.py) · [Quartic audit](scripts/audit_quartic.py) |
| Counting constraints | [Dimension and reconstruction](docs/dimension.md) · [Pinned permutations](docs/pins.md) | [Dimension](scripts/verify_dimension.py) · [Pins](scripts/verify_pins.py) · [Matrices](scripts/verify_pin_matrix.py) |
| Forcing with extra information | [One extra bit](docs/sharp.md) · [Nine-point extension](docs/sharp-nine.md) | [Pattern identities](scripts/verify_sharp.py) |
| Discrepancy | [Full ranks](docs/tv.md) · [Box discrepancy](docs/leveque.md) | Analytic proofs |

## Reproduce the results

From the repository root, use Python 3.9 or newer with the standard library and assertions enabled.

~~~sh
python3 -B scripts/verify_nine.py
python3 -B scripts/audit_coefficients.py
python3 -B scripts/audit_quartic.py
~~~

[All Python checks](scripts/README.md) cover the finite computations. The nine-point existence argument also uses analytic steps in the paper. It has no Lean formalization. For the signed theorem, extract the verified ZIP above and follow its README with Lean 4.19.0 and the pinned Mathlib checkout. The three original Lean directories and archived ZIPs retain their release paths.

[Directory and legacy path guide](docs/README.md) · [Historical overview and full four-point proof](docs/four-point.md)

These AI-assisted research notes have not been peer reviewed. Priority is unconfirmed. Whether one nonuniform distribution can match the independent count laws at every sample size remains open here.
