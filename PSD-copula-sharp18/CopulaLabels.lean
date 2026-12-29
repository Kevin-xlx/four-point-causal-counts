import CopulaCDF
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory
open scoped BigOperators
namespace PSDWedge
noncomputable section

def gridLabel {m : ℕ} (hm : 0<m) (x : ℝ) : Fin m :=
  ⟨min ⌊x*(m:ℝ)⌋₊ (m-1), by omega⟩

lemma gridLabel_measurable {m : ℕ} (hm : 0<m) : Measurable (gridLabel hm) := by
  let f : ℕ→Fin m := fun n => ⟨min n (m-1), by omega⟩
  exact (measurable_of_countable f).comp (Nat.measurable_floor.comp (measurable_id.mul measurable_const))

lemma gridLabel_bounds {m : ℕ} (hm : 0<m) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ((gridLabel hm x).val:ℝ)/(m:ℝ) ≤ x ∧
      x < (((gridLabel hm x).val:ℝ)+1)/(m:ℝ) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hprod : 0 ≤ x*(m:ℝ) := mul_nonneg hx.1 hm'.le
  have hf : ⌊x*(m:ℝ)⌋₊ < m := (Nat.floor_lt hprod).mpr (by nlinarith [mul_lt_mul_of_pos_right hx.2 hm'])
  unfold gridLabel
  dsimp
  rw [min_eq_left (by omega : ⌊x*(m:ℝ)⌋₊ ≤ m-1)]
  constructor
  · exact (div_le_iff₀ hm').mpr (Nat.floor_le hprod)
  · exact (lt_div_iff₀ hm').mpr (Nat.lt_floor_add_one _)

lemma gridLabel_iff {m : ℕ} (hm : 0<m) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (i : Fin m) :
    gridLabel hm x=i ↔ (i.val:ℝ)/(m:ℝ) ≤ x ∧ x < ((i.val:ℝ)+1)/(m:ℝ) := by
  constructor
  · intro h; rw [← h]; exact gridLabel_bounds hm hx
  · intro h
    let j := gridLabel hm x
    have hj := gridLabel_bounds hm hx
    have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
    change j=i
    change (j.val:ℝ)/(m:ℝ) ≤ x ∧ x < ((j.val:ℝ)+1)/(m:ℝ) at hj
    apply Fin.ext
    rcases lt_trichotomy j.val i.val with hlt|heq|hgt
    · have hle : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact False.elim ((not_lt_of_ge ((div_le_div_of_nonneg_right hle hm'.le).trans h.1)) hj.2)
    · exact heq
    · have hle : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact False.elim ((not_lt_of_ge ((div_le_div_of_nonneg_right hle hm'.le).trans hj.1)) h.2)

lemma gridLabel_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω→ℝ) (hX : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hU : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    {m : ℕ} (hm : 0<m) (i : Fin m) :
    μ.real {ω | gridLabel hm (X ω)=i} = (m:ℝ)⁻¹ := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have he : {ω | gridLabel hm (X ω)=i} =
      {ω | (i.val:ℝ)/(m:ℝ) ≤ X ω ∧ X ω < ((i.val:ℝ)+1)/(m:ℝ)} := by
    ext ω; exact gridLabel_iff hm (hX ω) i
  rw [he,hU]
  · ring
  · exact ⟨by positivity, (div_le_one hm').mpr (by exact_mod_cast i.isLt.le)⟩
  · exact ⟨by positivity, (div_le_one hm').mpr (by exact_mod_cast i.isLt)⟩
  · exact div_le_div_of_nonneg_right (by linarith) hm'.le

lemma cellMass_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {m : ℕ} (a b : Ω→Fin m)
    (ha : Measurable a) (hb : Measurable b) (i : Fin m) :
    ∑ j : Fin m, cellMass μ a b i j = μ.real {ω | a ω=i} := by
  let E (j : Fin m) := {ω | a ω=i ∧ b ω=j}
  have hE (j : Fin m) : MeasurableSet (E j) := (ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton j))
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    change Disjoint (E j) (E k)
    rw [Set.disjoint_left]
    intro ω hj hk
    exact hjk (hj.2.symm.trans hk.2)
  change (∑ j : Fin m, μ.real (E j)) = _
  rw [← measureReal_iUnion_fintype hd hE]
  congr 1
  ext ω
  simp [E]

lemma cellMass_cols {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {m : ℕ} (a b : Ω→Fin m)
    (ha : Measurable a) (hb : Measurable b) (j : Fin m) :
    ∑ i : Fin m, cellMass μ a b i j = μ.real {ω | b ω=j} := by
  have he (i : Fin m) : cellMass μ a b i j = cellMass μ b a j i := by
    unfold cellMass
    congr 1
    ext ω
    exact and_comm
  simp_rw [he]
  exact cellMass_rows μ b a hb ha j

#print axioms gridLabel_uniform
#print axioms cellMass_rows
end
end PSDWedge

