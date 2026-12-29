import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory

namespace VoyagerRankWedge

attribute [local instance] Classical.propDecidable

def Extreme (x y : Fin 3 → ℝ) : Prop :=
    (∀ i j, x i < x j ↔ y i < y j) ∨
    (∀ i j, x i < x j ↔ y j < y i)

def Agree (x y : Fin 3 → ℝ) (i j : Fin 3) : Prop := x i < x j ↔ y i < y j

noncomputable def K (x y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if Agree x y i j then 1 else -1

theorem order_flip (x : Fin 3 → ℝ) (hx : Function.Injective x) {i j : Fin 3} (hij : i ≠ j) :
    x i < x j ↔ ¬ x j < x i := by
  constructor
  · exact lt_asymm
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt h) (fun e => hij (hx e))

theorem agree_swap (x y : Fin 3 → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    {i j : Fin 3} (hij : i ≠ j) :
    Agree x y i j ↔ Agree x y j i := by
  unfold Agree
  rw [order_flip x hx hij, order_flip y hy hij]
  tauto

theorem reverse_iff_not_agree (x y : Fin 3 → ℝ) (hy : Function.Injective y)
    {i j : Fin 3} (hij : i ≠ j) :
    (x i < x j ↔ y j < y i) ↔ ¬ Agree x y i j := by
  unfold Agree
  rw [order_flip y hy hij]
  tauto

theorem extreme_iff_three_pairs (x y : Fin 3 → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    Extreme x y ↔ (Agree x y 0 1 ∧ Agree x y 0 2 ∧ Agree x y 1 2) ∨
      (¬Agree x y 0 1 ∧ ¬Agree x y 0 2 ∧ ¬Agree x y 1 2) := by
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨h 0 1,h 0 2,h 1 2⟩
    · exact Or.inr ⟨(reverse_iff_not_agree x y hy (by decide : (0:Fin 3)≠1)).mp (h 0 1),
        (reverse_iff_not_agree x y hy (by decide : (0:Fin 3)≠2)).mp (h 0 2),
        (reverse_iff_not_agree x y hy (by decide : (1:Fin 3)≠2)).mp (h 1 2)⟩
  · rintro (⟨h01,h02,h12⟩|⟨h01,h02,h12⟩)
    · left
      intro i j
      change Agree x y i j
      fin_cases i <;> fin_cases j
      all_goals first | exact h01 | exact h02 | exact h12 |
        exact (agree_swap x y hx hy (by decide : (0:Fin 3)≠1)).mp h01 |
        exact (agree_swap x y hx hy (by decide : (0:Fin 3)≠2)).mp h02 |
        exact (agree_swap x y hx hy (by decide : (1:Fin 3)≠2)).mp h12 |
        exact ⟨fun h => False.elim (lt_irrefl _ h), fun h => False.elim (lt_irrefl _ h)⟩
    · right
      intro i j
      by_cases hij : i=j
      · subst j
        exact ⟨fun h => False.elim (lt_irrefl _ h), fun h => False.elim (lt_irrefl _ h)⟩
      apply (reverse_iff_not_agree x y hy hij).mpr
      fin_cases i <;> fin_cases j
      all_goals first | exact False.elim (hij rfl) | exact h01 | exact h02 | exact h12 |
        exact fun h => h01 ((agree_swap x y hx hy (by decide : (0:Fin 3)≠1)).mpr h) |
        exact fun h => h02 ((agree_swap x y hx hy (by decide : (0:Fin 3)≠2)).mpr h) |
        exact fun h => h12 ((agree_swap x y hx hy (by decide : (1:Fin 3)≠2)).mpr h)

/-- Exact indicator identity: the two extreme patterns are all three concordant
pairs or all three discordant pairs. -/
theorem extreme_indicator (x y : Fin 3 → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (if Extreme x y then (1:ℝ) else 0) =
    (1 + K x y 0 1 * K x y 0 2 + K x y 0 1 * K x y 1 2 + K x y 0 2 * K x y 1 2)/4 := by
  classical
  rw [extreme_iff_three_pairs x y hx hy]
  by_cases a : Agree x y 0 1 <;> by_cases b : Agree x y 0 2 <;> by_cases c : Agree x y 1 2 <;>
    simp [K,a,b,c] <;> norm_num

theorem edge_agreement_is_sign_product (x y : Fin 3 → ℝ) (i j : Fin 3) :
    K x y i j = (if x i < x j then (1:ℝ) else -1) *
      (if y i < y j then (1:ℝ) else -1) := by
  classical
  by_cases a : x i < x j <;> by_cases b : y i < y j <;>
    simp [K,Agree,a,b]

/-- Integrate the pointwise identity. For exchangeable triples the three wedge
moments are equal; this turns the rank-event probability into the signed wedge. -/
theorem extreme_probability_of_wedge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y : Ω → Fin 3 → ℝ)
    (hx : ∀ᵐ ω ∂μ, Function.Injective (x ω))
    (hy : ∀ᵐ ω ∂μ, Function.Injective (y ω))
    (he : MeasurableSet {ω | Extreme (x ω) (y ω)})
    (f g h : Ω → ℝ)
    (hf : f =ᵐ[μ] fun ω => K (x ω) (y ω) 0 1 * K (x ω) (y ω) 0 2)
    (hg : g =ᵐ[μ] fun ω => K (x ω) (y ω) 0 1 * K (x ω) (y ω) 1 2)
    (hh : h =ᵐ[μ] fun ω => K (x ω) (y ω) 0 2 * K (x ω) (y ω) 1 2)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hhi : Integrable h μ)
    (hf_eq_g : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ)
    (hf_eq_h : ∫ ω, f ω ∂μ = ∫ ω, h ω ∂μ) :
    μ.real {ω | Extreme (x ω) (y ω)} = 1/4 + 3/4 * (∫ ω, f ω ∂μ) := by
  classical
  let E := {ω | Extreme (x ω) (y ω)}
  have H : (E.indicator (fun _ => (1:ℝ))) =ᵐ[μ]
      (fun ω => (1+f ω+g ω+h ω)/4) := by
    filter_upwards [hx,hy,hf,hg,hh] with ω hxω hyω hfω hgω hhω
    rw [Set.indicator_apply]
    change (if Extreme (x ω) (y ω) then (1:ℝ) else 0) = _
    rw [extreme_indicator _ _ hxω hyω, hfω, hgω, hhω]
  calc
    μ.real E = (∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂μ) := by
      rw [integral_indicator he, integral_const, smul_eq_mul, mul_one]
      rw [measureReal_def, measureReal_def, Measure.restrict_apply MeasurableSet.univ]
      simp [E]
    _ = (∫ ω, (1+f ω+g ω+h ω)/4 ∂μ) := integral_congr_ae H
    _ = 1/4 + 3/4 * (∫ ω, f ω ∂μ) := by
      rw [integral_div]
      change (∫ ω, (((fun _ : Ω => (1:ℝ)) + f + g) + h) ω ∂μ)/4 = _
      rw [integral_add' ((integrable_const (1:ℝ)).add hfi |>.add hgi) hhi,
        integral_add' ((integrable_const (1:ℝ)).add hfi) hgi, integral_add' (integrable_const _) hfi,
        integral_const, smul_eq_mul, mul_one, ← hf_eq_g, ← hf_eq_h]
      simp [measureReal_def, measure_univ]
      ring

end VoyagerRankWedge
