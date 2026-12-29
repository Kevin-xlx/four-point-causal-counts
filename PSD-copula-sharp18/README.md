# Lean verification of the sharp three-point inequality

[Mathematical statement and examples](../three-point.md) · [Main theorem](InversionCount.lean) · [Build log](verification.log)

For iid observations from an interchangeable copula with a positive semidefinite Markov operator, the verified inequality is
$$
 \frac13+18\int_0^1\int_0^1(C(x,y)-xy)^2\,dy\,dx
 \ \le\ \Pr(I_3=0\text{ or }I_3=3).
$$

[CopulaPSD.lean](CopulaPSD.lean) gives the symmetry and bounded-test-function hypotheses. [IIDTriples.lean](IIDTriples.lean) defines the actual threefold product measure. [IIDRank.lean](IIDRank.lean) proves `VoyagerIID.sharp18_iid_copula`, discharging the grid approximation for the rank event. [InversionCount.lean](InversionCount.lean) proves `PSDWedge.sharp18_inversion_count3` for the count of discordant pairs. The coordinates are in $[0,1)$, with uniform marginals. The strict CDF agrees with the usual CDF because both marginal laws are atomless. No joint density is required.

## Reproduce

The recorded verification used Lean 4.19.0 (commit `6caaee842e94`) and Mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). The [toolchain](lean-toolchain) and [dependency manifest](mathlib-pinned-manifest.json) record the versions. With Git, Bash, elan and Lake installed, run the following from this directory. The scratch copy keeps the original log intact. On macOS substitute `shasum -a 256 -c SHA256SUMS` for the first command.

~~~sh
sha256sum -c SHA256SUMS
work=$(mktemp -d)
mkdir "$work/proof"
cp *.lean verify.sh lean-toolchain "$work/proof/"
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git "$work/mathlib4"
(cd "$work/mathlib4" && lake exe cache get)
bash "$work/proof/verify.sh" "$work/mathlib4"
~~~

The script checks the Mathlib commit and compiles the 14 modules in dependency order. Inspect `$work/proof/verification.log` for `LEAN BUILD PASSED` and the axiom lists. The recorded log shows only `propext`, `Classical.choice` and `Quot.sound` for the main theorem. It includes two linter warnings. The example integral module was checked as the last, additional step in the same clean build directory. The replay script now includes that step in its loop. The published log replaces the temporary build directory prefix with `<build>/`. Source files, toolchain, manifest and script are byte-for-byte those checked in the verification bundle.

## Formal scope

[SharpnessReal.lean](SharpnessReal.lean) verifies equality of real integral expressions and a positive squared discrepancy for the $L_4$ example at parameter $1/2$, and the negative example's exact comparison moment $1/9$. [PSDWedge.lean](PSDWedge.lean) also checks rational identities and a positivity bound. The construction of the example probability measures and the full probabilistic interpretation of those integrals are justified in the mathematical note, outside the formal example checks. No Lean claim is made for the separate nine-point result.

## Module map

- `PSDWedge.lean` proves the finite Gram bound and contains rational example certificates.
- `CheckerboardLimit.lean`, `RankWedge.lean` and `GridWedgeProbability.lean` relate the finite calculation to ranks and control the approximation error.
- `CDFBridge.lean`, `CopulaCDF.lean`, `CopulaLabels.lean`, `CopulaPSD.lean` and `CopulaMain.lean` handle the CDF integral, cell masses and centered positivity.
- `IIDTriples.lean`, `IIDPermutation.lean` and `IIDRank.lean` establish the product law, permutation invariance and the iid rank result.
- `InversionCount.lean` identifies the rank event with the extreme inversion counts. `SharpnessReal.lean` supplies the real integral checks described above.
