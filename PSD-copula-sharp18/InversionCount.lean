import IIDRank

open MeasureTheory Filter
open scoped BigOperators Interval
namespace PSDWedge
open VoyagerCheckerboard VoyagerRankWedge VoyagerIID
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Three-point inversion count after ordering by the first coordinate.
With tie-free ranks it equals the number of discordant unordered pairs. -/
def inversionCount3 (x y : Fin 3 → ℝ) : ℕ :=
  (if Agree x y 0 1 then 0 else 1) + (if Agree x y 0 2 then 0 else 1) +
  (if Agree x y 1 2 then 0 else 1)

theorem inversionCount3_extreme_iff (x y : Fin 3 → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    VoyagerRankWedge.Extreme x y ↔ inversionCount3 x y = 0 ∨ inversionCount3 x y = 3 := by
  classical
  rw [extreme_iff_three_pairs x y hx hy]
  unfold inversionCount3
  by_cases h1 : Agree x y 0 1 <;> by_cases h2 : Agree x y 0 2 <;> by_cases h3 : Agree x y 1 2 <;>
    simp [h1,h2,h3]

theorem iid_inversion_extreme_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hx : ∀ᵐ ω ∂iid3 μ, Function.Injective (fun i => X (pick ω i)))
    (hy : ∀ᵐ ω ∂iid3 μ, Function.Injective (fun i => Y (pick ω i))) :
    (iid3 μ).real {ω | VoyagerRankWedge.Extreme (fun i => X (pick ω i)) (fun i => Y (pick ω i))}
      = (iid3 μ).real {ω | inversionCount3 (fun i => X (pick ω i)) (fun i => Y (pick ω i)) = 0 ∨
        inversionCount3 (fun i => X (pick ω i)) (fun i => Y (pick ω i)) = 3} := by
  apply measureReal_congr
  filter_upwards [hx,hy] with ω h1 h2
  exact propext (inversionCount3_extreme_iff _ _ h1 h2)


theorem sharp18_inversion_count3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (hS : CopulaSymmetric μ X Y) (hP : CopulaPositive μ X Y) :
    1/3+18*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (strictCDF μ X Y x y-x*y)^2) ≤
      (iid3 μ).real {ω | inversionCount3 (sampleValues X ω) (sampleValues Y ω) = 0 ∨
        inversionCount3 (sampleValues X ω) (sampleValues Y ω) = 3} := by
  unfold sampleValues
  rw [← iid_inversion_extreme_eq μ X Y (iid_injective_ae μ X hx hX) (iid_injective_ae μ Y hy hY)]
  exact sharp18_iid_copula μ X Y hXm hYm hx hy hX hY hS hP

#print axioms sharp18_inversion_count3
#print axioms inversionCount3_extreme_iff
#print axioms iid_inversion_extreme_eq
end
end PSDWedge

