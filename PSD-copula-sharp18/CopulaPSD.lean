import CopulaLabels
import GridWedgeProbability

open MeasureTheory
open scoped BigOperators
namespace PSDWedge
open VoyagerGridProbability
noncomputable section

/-- Positivity tested on every bounded measurable real function. This is the
quadratic form of the conditional Markov operator on such test functions. -/
def CopulaPositive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) : Prop :=
  ∀ f : ℝ→ℝ, Measurable f → (∃ M : ℝ, ∀ x, |f x|≤M) →
    0 ≤ ∫ ω, f (X ω)*f (Y ω) ∂μ

/-- Symmetry of the joint law on measurable rectangles. -/
def CopulaSymmetric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) : Prop :=
  ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
    μ.real {ω | X ω∈S ∧ Y ω∈T} = μ.real {ω | X ω∈T ∧ Y ω∈S}

lemma centered_matrix_psd_simple {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w : ι→ℝ) (hw : ∑ i,w i=1)
    (hr : ∀ i, ∑ j,P i j=w i) (hc : ∀ j, ∑ i,P i j=w j)
    (hs : ∀ i j, P i j=P j i)
    (hp : ∀ z : ι→ℝ, 0≤∑ i,∑ j, P i j * (z i*z j)) :
    Matrix.PosSemidef (fun i j => P i j-w i*w j : Matrix ι ι ℝ) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [TrivialStar.star_trivial]
    rw [hs j i,mul_comm (w j) (w i)]
  · intro z
    let a : ℝ := ∑ i,w i*z i
    have hpos := hp (fun i => z i-a)
    have heq : (∑ i,∑ j, P i j*((z i-a)*(z j-a))) =
        (∑ i,∑ j, P i j*(z i*z j))-a*a := by
      have hrow : (∑ i,∑ j,P i j*z i*a) = a*a := by
        simp only [← Finset.sum_mul, hr]
        rfl
      have hcol : (∑ i,∑ j,P i j*a*z j) = a*a := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hc]
        unfold a
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
      have hconst : (∑ i,∑ j,P i j*(a*a)) = a*a := by
        simp only [← Finset.sum_mul,hr,hw,one_mul]
      calc
        _ = (∑ i,∑ j,P i j*(z i*z j)) -
            (∑ i,∑ j,P i j*z i*a) -
            (∑ i,∑ j,P i j*a*z j) +
            (∑ i,∑ j,P i j*(a*a)) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
        _ = _ := by rw [hrow,hcol,hconst]; ring
    rw [heq] at hpos
    have hz : (∑ i,∑ j,w i*w j*(z i*z j)) = a*a := by
      unfold a
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    convert hpos using 1
    unfold dotProduct Matrix.mulVec
    simp only [Pi.star_apply,TrivialStar.star_trivial,Finset.mul_sum]
    rw [← hz, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring

lemma uniform_weight_sum {m : ℕ} (hm : 0<m) :
    ∑ i : Fin m, (m:ℝ)⁻¹ = 1 := by
  simp [nsmul_eq_mul, Nat.ne_of_gt hm]

theorem copula_grid_psd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (hS : CopulaSymmetric μ X Y) (hP : CopulaPositive μ X Y)
    {m : ℕ} (hm : 0<m) :
    let a := gridLabel hm ∘ X
    let b := gridLabel hm ∘ Y
    let Q : Matrix (Fin m) (Fin m) ℝ :=
      fun i j => cellMass μ a b i j-(m:ℝ)⁻¹*(m:ℝ)⁻¹
    Q.PosSemidef ∧ ∀ i, ∑ j,Q i j=0 := by
  let a := gridLabel hm ∘ X
  let b := gridLabel hm ∘ Y
  let P := cellMass μ a b
  have ha : Measurable a := (gridLabel_measurable hm).comp hXm
  have hb : Measurable b := (gridLabel_measurable hm).comp hYm
  have hr (i : Fin m) : ∑ j,P i j=(m:ℝ)⁻¹ := by
    exact (cellMass_rows μ a b ha hb i).trans (gridLabel_uniform μ X hx hX hm i)
  have hc (j : Fin m) : ∑ i,P i j=(m:ℝ)⁻¹ := by
    exact (cellMass_cols μ a b ha hb j).trans (gridLabel_uniform μ Y hy hY hm j)
  have hs (i j : Fin m) : P i j = P j i := by
    exact hS ((gridLabel hm) ⁻¹' {i}) ((gridLabel hm) ⁻¹' {j})
      (gridLabel_measurable hm (measurableSet_singleton i)) (gridLabel_measurable hm (measurableSet_singleton j))
  have hp (z : Fin m → ℝ) : 0≤∑ i,∑ j,P i j*(z i*z j) := by
    let f := z ∘ gridLabel hm
    have hf : Measurable f := (measurable_of_countable z).comp (gridLabel_measurable hm)
    have hbounded : ∃ M : ℝ, ∀ x, |f x|≤M := by
      refine ⟨∑ i, |z i|,fun x => ?_⟩
      exact Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (gridLabel hm x))
    have h := hP f hf hbounded
    have hi := (finite_lookup_integral μ a b (fun i j => z i*z j)
      (fun i j => (ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton j)))).2
    change 0≤∫ ω,z (a ω)*z (b ω) ∂μ at h
    rw [hi] at h
    simpa only [P,cellMass,mul_comm] using h
  change (Matrix.PosSemidef (fun i j => P i j-(m:ℝ)⁻¹*(m:ℝ)⁻¹ : Matrix (Fin m) (Fin m) ℝ)) ∧ _
  refine ⟨centered_matrix_psd_simple P (fun _ => (m:ℝ)⁻¹) (uniform_weight_sum hm) hr hc hs hp,?_⟩
  intro i
  change (∑ j,(P i j-(m:ℝ)⁻¹*(m:ℝ)⁻¹))=0
  rw [Finset.sum_sub_distrib,hr, ← Finset.mul_sum,uniform_weight_sum hm,mul_one,sub_self]

#print axioms copula_grid_psd
end
end PSDWedge

