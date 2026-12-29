import PSDWedge
import CheckerboardLimit
import RankWedge

open MeasureTheory Filter
open scoped BigOperators
namespace VoyagerGridProbability
open VoyagerCheckerboard
open VoyagerRankWedge
open PSDWedge

attribute [local instance] Classical.propDecidable

/-- Finite lookup tables integrate exactly against their cell probabilities. -/
theorem finite_lookup_integral {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → A) (b : Ω → B) (C : A → B → ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | a ω=i ∧ b ω=j}) :
    Integrable (fun ω => C (a ω) (b ω)) μ ∧
    (∫ ω, C (a ω) (b ω) ∂μ) = ∑ i, ∑ j, C i j * μ.real {ω | a ω=i ∧ b ω=j} := by
  classical
  let E (i : A) (j : B) := {ω | a ω=i ∧ b ω=j}
  let F (i : A) (j : B) := (E i j).indicator (fun _ => C i j)
  have hpoint (ω : Ω) : C (a ω) (b ω) = ∑ i, ∑ j, F i j ω := by
    symm
    rw [Finset.sum_eq_single (a ω)]
    · rw [Finset.sum_eq_single (b ω)]
      · simp [F,E,Set.indicator_apply]
      · intro j _ hj
        simp [F,E,Set.indicator_apply,Ne.symm hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [F,E,Set.indicator_apply,Ne.symm hi]
    · simp
  have hInt (i : A) (j : B) : Integrable (F i j) μ := (integrable_const _).indicator (hmeas i j)
  have hsum (i : A) : Integrable (fun ω => ∑ j, F i j ω) μ :=
    integrable_finset_sum _ (fun j _ => hInt i j)
  have H : (fun ω => C (a ω) (b ω)) = (fun ω => ∑ i, ∑ j, F i j ω) := funext hpoint
  rw [H]
  constructor
  · exact integrable_finset_sum _ (fun i _ => hsum i)
  · rw [integral_finset_sum _ (fun i _ => hsum i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hInt i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show F i j = (E i j).indicator (fun _ => C i j) by rfl, integral_indicator (hmeas i j),
      integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply MeasurableSet.univ]
    simp [E,measureReal_def,mul_comm]

def labels {m : ℕ} (c : Fin 3 → Fin m) : Fin m × Fin m × Fin m :=
  (c 0,c 1,c 2)

noncomputable def gridValue {m : ℕ} (a b : Fin 3 → Fin m) : ℝ :=
  gridWedge (a 0).val (a 1).val (a 2).val *
    gridWedge (b 0).val (b 1).val (b 2).val

/-- On independent cell-label triples, the checkerboard signed wedge is
exactly the finite tensor contraction, regardless of within-cell sampling. -/
theorem gridValue_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : ℕ}
    (a b : Ω → Fin 3 → Fin m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hmeas : ∀ i j : Fin m × Fin m × Fin m,
      MeasurableSet {ω | labels (a ω)=i ∧ labels (b ω)=j})
    (hmass : ∀ i j : Fin m × Fin m × Fin m,
      μ.real {ω | labels (a ω)=i ∧ labels (b ω)=j} =
        P i.1 j.1 * P i.2.1 j.2.1 * P i.2.2 j.2.2) :
    Integrable (fun ω => gridValue (a ω) (b ω)) μ ∧
    (∫ ω, gridValue (a ω) (b ω) ∂μ) = massTensorContraction P := by
  let C (i j : Fin m × Fin m × Fin m) := gridWedge i.1.val i.2.1.val i.2.2.val *
    gridWedge j.1.val j.2.1.val j.2.2.val
  have h := finite_lookup_integral μ (fun ω => labels (a ω)) (fun ω => labels (b ω)) C hmeas
  refine ⟨h.1,?_⟩
  unfold massTensorContraction
  change (∫ ω, C (labels (a ω)) (labels (b ω)) ∂μ) = _
  rw [h.2]
  simp only [hmass,C]

theorem gridSign_abs_le_one (i j : ℕ) : |gridSign i j| ≤ 1 := by
  unfold gridSign
  split <;> try norm_num
  split <;> norm_num

theorem gridWedge_abs_le_one (i j k : ℕ) : |gridWedge i j k| ≤ 1 := by
  by_cases he : i=j ∧ j=k
  · rcases he with ⟨hij,hjk⟩
    subst i; subst j
    norm_num [gridWedge,gridSign,abs_of_nonneg]
  · simp only [gridWedge,if_neg he,add_zero,abs_mul]
    exact (mul_le_mul (gridSign_abs_le_one i k) (gridSign_abs_le_one j k)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem gridValue_abs_le_one {m : ℕ} (a b : Fin 3 → Fin m) : |gridValue a b| ≤ 1 := by
  unfold gridValue
  rw [abs_mul]
  exact (mul_le_mul (gridWedge_abs_le_one _ _ _) (gridWedge_abs_le_one _ _ _)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem K_abs_one (x y : Fin 3 → ℝ) (i j : Fin 3) : |K x y i j|=1 := by
  unfold K
  split <;> norm_num

theorem gridSign_matches_real {m : ℕ} {x : Fin 3 → ℝ} {a : Fin 3 → Fin m}
    (h : respectsCells x a) {i j : Fin 3} (hij : a i ≠ a j) :
    gridSign (a i).val (a j).val = -(if x i < x j then (1:ℝ) else -1) := by
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · have hx := h i j hlt
    have hv : (a i).val < (a j).val := hlt
    simp [gridSign,hv,hx]
  · have hx := h j i hgt
    have hv : (a j).val < (a i).val := hgt
    simp [gridSign,Nat.not_lt_of_ge hv.le,hv,not_lt_of_ge hx.le]

/-- The two leaves need not occupy different cells: only their comparisons
with the common center matter for this wedge. -/
theorem gridWedge_matches_real {m : ℕ} {x : Fin 3 → ℝ} {a : Fin 3 → Fin m}
    (h : respectsCells x a) (h02 : a 0 ≠ a 2) (h12 : a 1 ≠ a 2) :
    gridWedge (a 0).val (a 1).val (a 2).val =
      (if x 0 < x 2 then (1:ℝ) else -1)*(if x 1 < x 2 then (1:ℝ) else -1) := by
  have he : ¬ ((a 0).val=(a 1).val ∧ (a 1).val=(a 2).val) := by
    intro ht
    exact h02 (Fin.ext (ht.1.trans ht.2))
  simp only [gridWedge,if_neg he,add_zero,gridSign_matches_real h h02,gridSign_matches_real h h12]
  ring

theorem gridValue_matches_real {m : ℕ} {x y : Fin 3 → ℝ} {a b : Fin 3 → Fin m}
    (hx : respectsCells x a) (hy : respectsCells y b)
    (ha02 : a 0 ≠ a 2) (ha12 : a 1 ≠ a 2) (hb02 : b 0 ≠ b 2) (hb12 : b 1 ≠ b 2) :
    gridValue a b = K x y 0 2 * K x y 1 2 := by
  rw [gridValue,gridWedge_matches_real hx ha02 ha12,gridWedge_matches_real hy hb02 hb12,
    edge_agreement_is_sign_product,edge_agreement_is_sign_product]
  ring

/-- Wedge approximation: the only possible mismatches are the four collisions
between a leaf and the center in one of the two coordinates. -/
theorem wedge_integral_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 0<m)
    (x y : Ω → Fin 3 → ℝ) (a b : Ω → Fin 3 → Fin m)
    (hx : ∀ᵐ ω ∂μ, respectsCells (x ω) (a ω))
    (hy : ∀ᵐ ω ∂μ, respectsCells (y ω) (b ω))
    (ha : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | a ω i=k ∧ a ω j=k} ≤ 1/(m:ℝ)^2)
    (hb : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | b ω i=k ∧ b ω j=k} ≤ 1/(m:ℝ)^2)
    (hbadmeas : MeasurableSet ({ω | a ω 0=a ω 2} ∪ {ω | a ω 1=a ω 2} ∪
      {ω | b ω 0=b ω 2} ∪ {ω | b ω 1=b ω 2}))
    (f : Ω → ℝ) (hfi : Integrable f μ)
    (hf : f =ᵐ[μ] fun ω => K (x ω) (y ω) 0 2 * K (x ω) (y ω) 1 2)
    (hgi : Integrable (fun ω => gridValue (a ω) (b ω)) μ) :
    |(∫ ω, f ω ∂μ) - (∫ ω, gridValue (a ω) (b ω) ∂μ)| ≤ 8/(m:ℝ) := by
  let a02 := {ω | a ω 0=a ω 2}
  let a12 := {ω | a ω 1=a ω 2}
  let b02 := {ω | b ω 0=b ω 2}
  let b12 := {ω | b ω 1=b ω 2}
  let Bad := a02 ∪ a12 ∪ b02 ∪ b12
  have ha02 : μ.real a02 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (ha 0 2 (by decide))
  have ha12 : μ.real a12 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (ha 1 2 (by decide))
  have hb02 : μ.real b02 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (hb 0 2 (by decide))
  have hb12 : μ.real b12 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (hb 1 2 (by decide))
  have hBad : μ.real Bad ≤ 4/(m:ℝ) := by
    unfold Bad
    have s1 := measureReal_union_le (μ := μ) a02 a12
    have s2 := measureReal_union_le (μ := μ) (a02 ∪ a12) b02
    have s3 := measureReal_union_le (μ := μ) (a02 ∪ a12 ∪ b02) b12
    calc
      _ ≤ 4*(1/(m:ℝ)) := by linarith
      _ = _ := by ring
  have hpoint : ∀ᵐ ω ∂μ, |f ω-gridValue (a ω) (b ω)| ≤ Bad.indicator (fun _ => (2:ℝ)) ω := by
    filter_upwards [hx,hy,hf] with ω hxω hyω hfω
    by_cases hB : ω ∈ Bad
    · rw [Set.indicator_of_mem hB]
      calc
        _ ≤ |f ω| + |gridValue (a ω) (b ω)| := abs_sub _ _
        _ ≤ 2 := by
          have h := gridValue_abs_le_one (a ω) (b ω)
          rw [hfω,abs_mul,K_abs_one,K_abs_one,one_mul]
          linarith
    · simp only [Set.indicator_apply,if_neg hB]
      have ha0 : a ω 0 ≠ a ω 2 := fun h => hB (Or.inl (Or.inl (Or.inl h)))
      have ha1 : a ω 1 ≠ a ω 2 := fun h => hB (Or.inl (Or.inl (Or.inr h)))
      have hb0 : b ω 0 ≠ b ω 2 := fun h => hB (Or.inl (Or.inr h))
      have hb1 : b ω 1 ≠ b ω 2 := fun h => hB (Or.inr h)
      rw [hfω, gridValue_matches_real hxω hyω ha0 ha1 hb0 hb1, sub_self, abs_zero]
  rw [← integral_sub hfi hgi]
  calc
    _ ≤ (∫ ω, |f ω-gridValue (a ω) (b ω)| ∂μ) := abs_integral_le_integral_abs
    _ ≤ (∫ ω, Bad.indicator (fun _ => (2:ℝ)) ω ∂μ) :=
      integral_mono_ae (hfi.sub hgi).abs ((integrable_const _).indicator hbadmeas) hpoint
    _ = 2*μ.real Bad := by
      rw [integral_indicator hbadmeas, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply MeasurableSet.univ]
      simp [measureReal_def,mul_comm,Bad,a02,a12,b02,b12]
    _ ≤ 8/(m:ℝ) := by
      calc
        _ ≤ 2*(4/(m:ℝ)) := by linarith
        _ = _ := by ring

/-- Compare the actual rank-extreme probability to the finite cell-mass
contraction, with explicit 6/m error. No checkerboard measure is constructed. -/
theorem rank_grid_probability_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 0<m)
    (x y : Ω → Fin 3 → ℝ) (a b : Ω → Fin 3 → Fin m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hxi : ∀ᵐ ω ∂μ, Function.Injective (x ω)) (hyi : ∀ᵐ ω ∂μ, Function.Injective (y ω))
    (hx : ∀ᵐ ω ∂μ, respectsCells (x ω) (a ω))
    (hy : ∀ᵐ ω ∂μ, respectsCells (y ω) (b ω))
    (ha : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | a ω i=k ∧ a ω j=k} ≤ 1/(m:ℝ)^2)
    (hb : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | b ω i=k ∧ b ω j=k} ≤ 1/(m:ℝ)^2)
    (hbadmeas : MeasurableSet ({ω | a ω 0=a ω 2} ∪ {ω | a ω 1=a ω 2} ∪
      {ω | b ω 0=b ω 2} ∪ {ω | b ω 1=b ω 2}))
    (hmeas : ∀ i j : Fin m × Fin m × Fin m,
      MeasurableSet {ω | labels (a ω)=i ∧ labels (b ω)=j})
    (hmass : ∀ i j : Fin m × Fin m × Fin m,
      μ.real {ω | labels (a ω)=i ∧ labels (b ω)=j} =
        P i.1 j.1 * P i.2.1 j.2.1 * P i.2.2 j.2.2)
    (he : MeasurableSet {ω | VoyagerRankWedge.Extreme (x ω) (y ω)})
    (f g h : Ω → ℝ)
    (hf : f =ᵐ[μ] fun ω => K (x ω) (y ω) 0 1 * K (x ω) (y ω) 0 2)
    (hg : g =ᵐ[μ] fun ω => K (x ω) (y ω) 0 1 * K (x ω) (y ω) 1 2)
    (hh : h =ᵐ[μ] fun ω => K (x ω) (y ω) 0 2 * K (x ω) (y ω) 1 2)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hhi : Integrable h μ)
    (hf_eq_g : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ)
    (hf_eq_h : ∫ ω, f ω ∂μ = ∫ ω, h ω ∂μ) :
    |μ.real {ω | VoyagerRankWedge.Extreme (x ω) (y ω)} -
      (1+3*massTensorContraction P)/4| ≤ 6/(m:ℝ) := by
  have ht := gridValue_integral μ a b P hmeas hmass
  have hew := wedge_integral_error μ m hm x y a b hx hy ha hb hbadmeas h hhi hh ht.1
  have hep := extreme_probability_of_wedge μ x y hxi hyi he f g h hf hg hh hfi hgi hhi hf_eq_g hf_eq_h
  rw [ht.2] at hew
  rw [hep,hf_eq_h]
  rw [show (1/4+3/4*(∫ ω,h ω ∂μ))-(1+3*massTensorContraction P)/4 =
    (3/4)*((∫ ω,h ω ∂μ)-massTensorContraction P) by ring,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ)/4)]
  calc
    _ ≤ (3/4)*(8/(m:ℝ)) := mul_le_mul_of_nonneg_left hew (by norm_num)
    _ = _ := by ring

/-- A centered matrix of test-vector bilinear masses satisfies mathlib's actual
matrix PSD predicate, not merely an abstract quadratic-form premise. -/
theorem centered_psd_matrix {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (e₀ : V)
    (hB : ∀ u, 0 ≤ B u u) (hSym : ∀ u v, B u v = B v u)
    (he : ∀ u, B u e₀=L u) (hL : L e₀=1) (e : ι → V) :
    Matrix.PosSemidef (fun i j => B (e i) (e j)-L (e i)*L (e j) : Matrix ι ι ℝ) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [TrivialStar.star_trivial]
    rw [hSym (e j) (e i),mul_comm (L (e j)) (L (e i))]
  · intro z
    have h := centered_finite_compression B L e₀ hB hSym he hL e z
    unfold dotProduct Matrix.mulVec
    simp only [Pi.star_apply,TrivialStar.star_trivial,Finset.mul_sum]
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The centered mass matrix has zero row sums when the finite vectors
partition the constant vector. -/
theorem centered_matrix_row_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (e₀ : V)
    (he : ∀ u, B u e₀=L u) (hL : L e₀=1) (e : ι → V)
    (hsum : ∑ i, e i=e₀) (i : ι) :
    ∑ j, (B (e i) (e j)-L (e i)*L (e j))=0 := by
  rw [Finset.sum_sub_distrib,← map_sum,← Finset.mul_sum,← map_sum,hsum,he,hL,mul_one,sub_self]

/-- End-to-end transfer from finite PSD checkerboard estimates once actual
rank and CDF errors are bounded. The finite inequality used here is a theorem
imported from PSDWedge, not a premise. -/
theorem sharp18_from_grid_statistics (p R : ℝ)
    (w : (m : ℕ) → Fin m → ℝ) (Q : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ)
    (hw : ∀ m : ℕ, 1≤m → ∑ i,w m i=1)
    (hQ : ∀ m : ℕ, 1≤m → (Q m).PosSemidef)
    (hc : ∀ m : ℕ, 1≤m → ∀ i, ∑ j,Q m i j=0)
    (hp : ∀ m : ℕ, 1≤m →
      |p-(1+3*massTensorContraction (fun i j => w m i*w m j+Q m i j))/4| ≤ 6/(m:ℝ))
    (hR : ∀ m : ℕ, 1≤m → |R-cdfCellL2Sq (w m) (Q m)| ≤ 8/(m:ℝ)) :
    1/3+18*R ≤ p := by
  let pₘ (m : ℕ) := (1+3*massTensorContraction (fun i j => w m i*w m j+Q m i j))/4
  let Rₘ (m : ℕ) := cdfCellL2Sq (w m) (Q m)
  apply sharp18_checkerboard_limit pₘ Rₘ p R
  · intro n hn
    rw [abs_sub_comm]
    exact hp n hn
  · intro n hn
    rw [abs_sub_comm]
    exact hR n hn
  · intro n hn
    exact checkerboard_psd_cdf (w n) (hw n hn) (Q n) (hQ n hn) (hc n hn)

end VoyagerGridProbability
