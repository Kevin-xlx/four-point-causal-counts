# Lean verification of the PSD four-point bound

[Statement and short proof](../four-point-psd.md) · [Main theorem](FourPointPSD.lean) · [Build log](verification.log) · [Dependency log](sharp18-dependency.check.log)

`FourPointProduct.psd_four_iid_stability` proves $16E\le\delta$ for actual iid observations from a symmetric copula satisfying positivity on bounded measurable real tests. Here $E$ is the squared CDF discrepancy integrated against area and $\delta$ is half the sum of absolute differences between the seven inversion-count probabilities and $(1,3,5,6,5,3,1)/24$. The proof requires no assumed score identity or moment reduction.

## What was checked

- [FourPointProduct.lean](FourPointProduct.lean) constructs the product laws and proves the permutation and overlapping/disjoint edge identities.
- [FourPointMoments.lean](FourPointMoments.lean) computes the first and second moments for three and four labels.
- [FourPointCount.lean](FourPointCount.lean) proves `actual_four_three_excess` for the distribution of the count.
- [FourPointScalar.lean](FourPointScalar.lean) defines the flat law, total variation and the score bound. The additional theorem `FourPointCertificate.nsd_scalar_stability` is **only an implication under scalar premises**. The passage from an actual negative semidefinite copula to those premises is outside this verification.
- [FourPointPSD.lean](FourPointPSD.lean) proves `pi4_injective_ae`, `fourLaw_actual_ranks`, `fourLawNested_tau` and `threeEndProb_eq_actual` and combines them with the prior three-point bound. The terminal theorem uses the nested product of four copies of the probability measure.

The recorded build uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The logs include linter warnings. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce in a fresh directory

From this directory in the repository, use Bash, Git, Python 3, unzip and an elan installation with Lake. The [previous release archive](../PSD-copula-sharp18-Lean-verified.zip) is a required input. The script checks its size and SHA-256, rebuilds its 14 modules and compiles the five new modules. Use a copy to keep the recorded logs unchanged. On macOS the first line may be replaced by `shasum -a 256 -c SHA256SUMS`.

~~~sh
sha256sum -c SHA256SUMS
work=$(mktemp -d)
mkdir "$work/four"
cp *.lean verify.sh lean-toolchain "$work/four/"
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git "$work/mathlib4"
(cd "$work/mathlib4" && lake exe cache get)
bash "$work/four/verify.sh" "$work/mathlib4" "$(pwd)/../PSD-copula-sharp18-Lean-verified.zip"
~~~

Inspect `$work/four/verification.log` for `LEAN CLEAN BUILD PASSED` and the main theorem's axiom list. The source archive attached to the four-point release has its original packaging README and checksums. In this directory the README and its checksum were adapted for the repository. The five modules, script, toolchain, pinned manifest and both compiler logs are unchanged.
