import NSDClosure
open MeasureTheory
namespace SignedFour.Bridge
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ}
/-- The actual mixed four-point identity, with no Remaining premises. -/
theorem mixed_R_actual (hx : Axis μ X) (hy : Axis μ Y) :
    score μ X Y = 6*E μ X Y + 8*W μ X Y + 4*B μ X Y
      - 6*L μ X Y - 12*DT μ X Y + 5*tau μ X Y ^ 2/16 :=
  mixed_R_of_remaining μ X Y hx hy (actual_remaining hx hy)
#print axioms mixed_R_actual
end
end SignedFour.Bridge
