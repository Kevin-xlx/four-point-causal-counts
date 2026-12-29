import CopulaPSD

open MeasureTheory
open scoped BigOperators Interval
namespace PSDWedge
open VoyagerGridProbability VoyagerCheckerboard
noncomputable section

def copulaGridMass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ)
    (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  if h : 0<m then cellMass μ (gridLabel h ∘ X) (gridLabel h ∘ Y) else 0

def copulaGridCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ)
    (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => copulaGridMass μ X Y m i j-(m:ℝ)⁻¹*(m:ℝ)⁻¹

/-- All analytic and finite PSD components combined, leaving the rank-probability
comparison as the only hypothesis to discharge using independent sampling. -/
theorem sharp18_copula_from_rank {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (hS : CopulaSymmetric μ X Y) (hP : CopulaPositive μ X Y)
    (p : ℝ)
    (hrank : ∀ m : ℕ, 1≤m →
      |p-(1+3*massTensorContraction (copulaGridMass μ X Y m))/4|≤6/(m:ℝ)) :
    1/3+18*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (strictCDF μ X Y x y-x*y)^2) ≤ p := by
  apply sharp18_from_grid_statistics p _ (fun m _ => (m:ℝ)⁻¹) (copulaGridCentered μ X Y)
  · intro m hm
    exact uniform_weight_sum hm
  · intro m hm
    unfold copulaGridCentered copulaGridMass
    simp only [dif_pos (show 0<m from hm)]
    exact (copula_grid_psd μ X Y hXm hYm hx hy hX hY hS hP hm).1
  · intro m hm i
    unfold copulaGridCentered copulaGridMass
    simp only [dif_pos (show 0<m from hm)]
    exact (copula_grid_psd μ X Y hXm hYm hx hy hX hY hS hP hm).2 i
  · intro m hm
    have he : (fun i j => (m:ℝ)⁻¹*(m:ℝ)⁻¹+copulaGridCentered μ X Y m i j) = copulaGridMass μ X Y m := by
      ext i j
      unfold copulaGridCentered
      ring
    rw [he]
    exact hrank m hm
  · intro m hm
    rw [abs_sub_comm]
    unfold copulaGridCentered copulaGridMass
    simp only [dif_pos (show 0<m from hm)]
    refine (copula_cdf_error hm μ X Y hx hy hX hY (gridLabel hm ∘ X) (gridLabel hm ∘ Y)
      (fun ω => gridLabel_bounds hm (hx ω)) (fun ω => gridLabel_bounds hm (hy ω)) ?_).trans ?_
    · intro i j
      exact ((gridLabel_measurable hm).comp hXm (measurableSet_singleton i)).inter
        ((gridLabel_measurable hm).comp hYm (measurableSet_singleton j))
    · have hm' : (0:ℝ)≤m := Nat.cast_nonneg _
      exact div_le_div_of_nonneg_right (by norm_num) hm'

#print axioms sharp18_copula_from_rank
end
end PSDWedge

