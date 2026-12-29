import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic

open Filter Topology MeasureTheory
open scoped BigOperators
open scoped ENNReal

namespace VoyagerCheckerboard

/-- Lower grid point; for positive m the error is < 1/m. -/
noncomputable def gridBelow (m : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (m : ℝ)⌋ : ℝ) / (m : ℝ)

theorem gridBelow_bounds (m : ℕ) (hm : 0 < m) (x : ℝ) :
    gridBelow m x ≤ x ∧ x - gridBelow m x < 1 / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl := Int.floor_le (x * (m : ℝ))
  have hu := Int.lt_floor_add_one (x * (m : ℝ))
  constructor
  · unfold gridBelow
    apply (div_le_iff₀ hmR).2
    exact hl
  · unfold gridBelow
    apply (lt_div_iff₀ hmR).2
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hmR)]
    linarith

theorem gridBelow_mem (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    gridBelow m x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold gridBelow
    apply div_nonneg
    · exact_mod_cast (Int.floor_nonneg.2 (mul_nonneg hx.1 (Nat.cast_nonneg m)))
    · positivity
  · exact (gridBelow_bounds m hm x).1.trans hx.2

/-- Every bivariate copula is 1-Lipschitz in the ℓ¹ metric on the unit square. -/
def SquareLipschitz (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y u v : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
    |F x y - F u v| ≤ |x-u| + |y-v|

/-- Checkerboard interpolation agrees with the original function on the grid.
This lemma turns that exact agreement and two Lipschitz bounds into uniform approximation. -/
theorem checkerboard_uniform_error (m : ℕ) (hm : 0 < m) (F G : ℝ → ℝ → ℝ)
    (hF : SquareLipschitz F) (hG : SquareLipschitz G)
    (hagree : ∀ i j : ℤ, ((i:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 →
      ((j:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 →
      F ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)) = G ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |F x y - G x y| ≤ 4 / (m:ℝ) := by
  have hxr := gridBelow_bounds m hm x
  have hyr := gridBelow_bounds m hm y
  have hxm := gridBelow_mem m hm hx
  have hym := gridBelow_mem m hm hy
  have hf := hF x y (gridBelow m x) (gridBelow m y) hx hy hxm hym
  have hg := hG x y (gridBelow m x) (gridBelow m y) hx hy hxm hym
  have ha : F (gridBelow m x) (gridBelow m y) = G (gridBelow m x) (gridBelow m y) := by
    exact hagree ⌊x * (m:ℝ)⌋ ⌊y * (m:ℝ)⌋ hxm hym
  have hdecomp : F x y - G x y =
      (F x y - F (gridBelow m x) (gridBelow m y)) -
      (G x y - G (gridBelow m x) (gridBelow m y)) := by rw [ha]; ring
  rw [hdecomp]
  have htri := abs_sub
    (F x y - F (gridBelow m x) (gridBelow m y))
    (G x y - G (gridBelow m x) (gridBelow m y))
  rw [abs_of_nonneg (sub_nonneg.mpr hxr.1), abs_of_nonneg (sub_nonneg.mpr hyr.1)] at hf hg
  refine htri.trans ((add_le_add hf hg).trans ?_)
  calc
    _ ≤ 4 * (1 / (m:ℝ)) := by linarith [hxr.2, hyr.2]
    _ = 4 / (m:ℝ) := by ring

/-- Uniform CDF error also controls pointwise squared copula discrepancy. -/
theorem squared_discrepancy_error (a b q ε : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (hab : |a-b| ≤ ε) :
    |(a-q)^2 - (b-q)^2| ≤ 2*ε := by
  rw [show (a-q)^2 - (b-q)^2 = (a-b)*(a+b-2*q) by ring, abs_mul]
  have hsum : |a+b-2*q| ≤ 2 := by
    apply abs_le.mpr
    constructor
    · linarith [ha.1, hb.1, hq.2]
    · linarith [ha.2, hb.2, hq.1]
  have := mul_le_mul hab hsum (abs_nonneg _) (le_trans (abs_nonneg _) hab)
  linarith

/-- Cell labels strictly preserve order whenever they are different. -/
def respectsCells {ι : Type*} {m : ℕ} (x : ι → ℝ) (c : ι → Fin m) : Prop :=
  ∀ i j, c i < c j → x i < x j

theorem order_reflected_by_injective_cells {ι : Type*} {m : ℕ}
    {x : ι → ℝ} {c : ι → Fin m} (h : respectsCells x c)
    (hc : Function.Injective c) (i j : ι) :
    x i < x j ↔ c i < c j := by
  refine ⟨?_, h i j⟩
  intro hxy
  rcases lt_trichotomy (c i) (c j) with hlt | heq | hgt
  · exact hlt
  · have e := hc heq
    subst j
    exact False.elim ((lt_irrefl _) hxy)
  · exact False.elim ((not_lt_of_ge (le_of_lt (h j i hgt))) hxy)

/-- I=0 or I=3 for a triple with distinct coordinates. -/
def Extreme {ι : Type*} (x y : ι → ℝ) : Prop :=
    (∀ i j, x i < x j ↔ y i < y j) ∨
    (∀ i j, x i < x j ↔ y j < y i)

theorem extreme_invariant_without_cell_collision {ι : Type*} {m : ℕ}
    {x y x' y' : ι → ℝ} {a b : ι → Fin m}
    (hx : respectsCells x a) (hx' : respectsCells x' a)
    (hy : respectsCells y b) (hy' : respectsCells y' b)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Extreme x y ↔ Extreme x' y' := by
  have rx (i j : ι) : x i < x j ↔ x' i < x' j :=
    (order_reflected_by_injective_cells hx ha i j).trans
      (order_reflected_by_injective_cells hx' ha i j).symm
  have ry (i j : ι) : y i < y j ↔ y' i < y' j :=
    (order_reflected_by_injective_cells hy hb i j).trans
      (order_reflected_by_injective_cells hy' hb i j).symm
  constructor
  · rintro (e|e)
    · exact Or.inl (fun i j => (rx i j).symm.trans ((e i j).trans (ry i j)))
    · exact Or.inr (fun i j => (rx i j).symm.trans ((e i j).trans (ry j i)))
  · rintro (e|e)
    · exact Or.inl (fun i j => (rx i j).trans ((e i j).trans (ry i j).symm))
    · exact Or.inr (fun i j => (rx i j).trans ((e i j).trans (ry j i).symm))

/-- The final numerical limit is valid for any two convergent statistics.
This theorem does not assume any copula forcing conclusion. -/
theorem pass_sharp18_to_limit (p R : ℕ → ℝ) (p₀ R₀ : ℝ)
    (hp : Tendsto p atTop (𝓝 p₀)) (hR : Tendsto R atTop (𝓝 R₀))
    (hineq : ∀ n, 1/3 + 18*R n ≤ p n) :
    1/3 + 18*R₀ ≤ p₀ := by
  have hleft : Tendsto (fun n => 1/3 + 18*R n) atTop (𝓝 (1/3 + 18*R₀)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hR)
  exact le_of_tendsto_of_tendsto' hleft hp hineq

/-- Uniform error between two integrable functions bounds their integrals. -/
theorem integral_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (ε : ℝ) (hε : ∀ x, |f x-g x| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ μ.real Set.univ * ε := by
  rw [← integral_sub hf hg]
  calc
    _ ≤ (∫ x, |f x - g x| ∂μ) := abs_integral_le_integral_abs
    _ ≤ (∫ _ : Ω, ε ∂μ) := integral_mono_ae (hf.sub hg).abs (integrable_const _) (Filter.Eventually.of_forall hε)
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- A direct inverse-size discrepancy estimate implies ordinary convergence. -/
theorem tendsto_of_inverse_error (f : ℕ → ℝ) (a k : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → |f n-a| ≤ k/(n:ℝ)) :
    Tendsto f atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => k / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [he, eventually_ge_atTop 1] with n hn hge
  rw [Real.dist_eq, sub_zero] at hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h n hge) (lt_of_le_of_lt (le_abs_self _) hn)

/-- Probability of a finite union bounded by the sum of the individual bounds. -/
theorem finite_union_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] (E : ι → Set Ω)
    (b : ℝ) (hb : 0 ≤ b) (hE : ∀ i, μ.real (E i) ≤ b) :
    μ.real (⋃ i, E i) ≤ (Fintype.card ι:ℝ)*b := by
  have hμ : μ (⋃ i, E i) ≤ ∑ i, μ (E i) := by
    rw [← tsum_fintype]
    exact measure_iUnion_le _
  have hbound (i : ι) : μ (E i) ≤ ENNReal.ofReal b := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hb]
    exact hE i
  have hs : μ (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)*b) := by
    calc
      _ ≤ ∑ i, μ (E i) := hμ
      _ ≤ ∑ i : ι, ENNReal.ofReal b := Finset.sum_le_sum (fun i _ => hbound i)
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb)]; simp
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hs
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hb)] at hreal

/-- If indicators of two events agree outside Bad, their probability difference
is bounded by the probability of Bad. -/
theorem event_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A B Bad : Set Ω)
    (he : ∀ ω, ω ∉ Bad → (ω ∈ A ↔ ω ∈ B)) :
    |μ.real A - μ.real B| ≤ μ.real Bad := by
  have ha : A ⊆ B ∪ Bad := by
    intro ω hω
    by_cases hbad : ω ∈ Bad
    · exact Or.inr hbad
    · exact Or.inl ((he ω hbad).mp hω)
  have hb : B ⊆ A ∪ Bad := by
    intro ω hω
    by_cases hbad : ω ∈ Bad
    · exact Or.inr hbad
    · exact Or.inl ((he ω hbad).mpr hω)
  have ha' := (measureReal_mono (μ := μ) ha).trans (measureReal_union_le B Bad)
  have hb' := (measureReal_mono (μ := μ) hb).trans (measureReal_union_le A Bad)
  apply abs_le.mpr
  constructor <;> linarith

/-- Equal independent uniform labels collide with probability at most 1/m.
The per-cell premise is the exact one supplied by independent sampling. -/
theorem collision_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (m : ℕ) (hm : 0 < m) (a b : Ω → Fin m)
    (hc : ∀ i, μ.real {ω | a ω = i ∧ b ω = i} ≤ 1/(m:ℝ)^2) :
    μ.real {ω | a ω = b ω} ≤ 1/(m:ℝ) := by
  have hset : {ω | a ω = b ω} = ⋃ i : Fin m, {ω | a ω = i ∧ b ω = i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨b ω,h,rfl⟩
    · rintro ⟨i,ha,hb⟩
      exact ha.trans hb.symm
  rw [hset]
  have h := finite_union_bound μ (fun i : Fin m => {ω | a ω=i ∧ b ω=i})
    (1/(m:ℝ)^2) (by positivity) hc
  simp only [Fintype.card_fin] at h
  refine h.trans ?_
  have hmR : (m:ℝ) ≠ 0 := by positivity
  have heq : (m:ℝ)*(1/(m:ℝ)^2) = 1/(m:ℝ) := by field_simp; ring
  exact heq.le

/-- For three labels, absence of their three pairwise collisions implies injectivity. -/
theorem injective_triple {m : ℕ} {c : Fin 3 → Fin m}
    (h01 : c 0 ≠ c 1) (h02 : c 0 ≠ c 2) (h12 : c 1 ≠ c 2) :
    Function.Injective c := by
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals first | exact False.elim (h01 he) | exact False.elim (h01 he.symm) |
    exact False.elim (h02 he) | exact False.elim (h02 he.symm) |
    exact False.elim (h12 he) | exact False.elim (h12 he.symm)

/-- Both samples have the same cell labels on the coupling space. Outside the six
possible pairwise label collisions, their extreme-pattern indicators agree. -/
theorem extreme_coupling_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (m : ℕ) (hm : 0 < m)
    (x y x' y' : Ω → Fin 3 → ℝ) (a b : Ω → Fin 3 → Fin m)
    (hx : ∀ ω, respectsCells (x ω) (a ω)) (hx' : ∀ ω, respectsCells (x' ω) (a ω))
    (hy : ∀ ω, respectsCells (y ω) (b ω)) (hy' : ∀ ω, respectsCells (y' ω) (b ω))
    (ha : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | a ω i=k ∧ a ω j=k} ≤ 1/(m:ℝ)^2)
    (hb : ∀ i j : Fin 3, i < j → ∀ k, μ.real {ω | b ω i=k ∧ b ω j=k} ≤ 1/(m:ℝ)^2) :
    |μ.real {ω | Extreme (x ω) (y ω)} - μ.real {ω | Extreme (x' ω) (y' ω)}| ≤ 6/(m:ℝ) := by
  let a01 := {ω | a ω 0 = a ω 1}
  let a02 := {ω | a ω 0 = a ω 2}
  let a12 := {ω | a ω 1 = a ω 2}
  let b01 := {ω | b ω 0 = b ω 1}
  let b02 := {ω | b ω 0 = b ω 2}
  let b12 := {ω | b ω 1 = b ω 2}
  let Bad := a01 ∪ a02 ∪ a12 ∪ b01 ∪ b02 ∪ b12
  have h01a : μ.real a01 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (ha 0 1 (by decide))
  have h02a : μ.real a02 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (ha 0 2 (by decide))
  have h12a : μ.real a12 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (ha 1 2 (by decide))
  have h01b : μ.real b01 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (hb 0 1 (by decide))
  have h02b : μ.real b02 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (hb 0 2 (by decide))
  have h12b : μ.real b12 ≤ 1/(m:ℝ) := collision_bound μ m hm _ _ (hb 1 2 (by decide))
  have hBad : μ.real Bad ≤ 6/(m:ℝ) := by
    unfold Bad
    have s1 := measureReal_union_le (μ := μ) a01 a02
    have s2 := measureReal_union_le (μ := μ) (a01 ∪ a02) a12
    have s3 := measureReal_union_le (μ := μ) (a01 ∪ a02 ∪ a12) b01
    have s4 := measureReal_union_le (μ := μ) (a01 ∪ a02 ∪ a12 ∪ b01) b02
    have s5 := measureReal_union_le (μ := μ) (a01 ∪ a02 ∪ a12 ∪ b01 ∪ b02) b12
    calc
      _ ≤ 6 * (1/(m:ℝ)) := by linarith
      _ = _ := by ring
  refine (event_error μ _ _ Bad ?_).trans hBad
  intro ω hw
  have ha01 : a ω 0 ≠ a ω 1 := by
    intro he; apply hw; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he))))
  have ha02 : a ω 0 ≠ a ω 2 := by
    intro he; apply hw; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have ha12 : a ω 1 ≠ a ω 2 := by
    intro he; apply hw; exact Or.inl (Or.inl (Or.inl (Or.inr he)))
  have hb01 : b ω 0 ≠ b ω 1 := by
    intro he; apply hw; exact Or.inl (Or.inl (Or.inr he))
  have hb02 : b ω 0 ≠ b ω 2 := by
    intro he; apply hw; exact Or.inl (Or.inr he)
  have hb12 : b ω 1 ≠ b ω 2 := by
    intro he; apply hw; exact Or.inr he
  exact extreme_invariant_without_cell_collision (hx ω) (hx' ω) (hy ω) (hy' ω)
    (injective_triple ha01 ha02 ha12) (injective_triple hb01 hb02 hb12)

/-- Half-open cell membership implies the order-consistency premise of the coupling. -/
theorem respectsCells_of_cell_intervals {ι : Type*} {m : ℕ} (hm : 0 < m)
    (x : ι → ℝ) (c : ι → Fin m)
    (h : ∀ i, ((c i).val:ℝ)/(m:ℝ) ≤ x i ∧
      x i < (((c i).val:ℝ)+1)/(m:ℝ)) :
    respectsCells x c := by
  intro i j hij
  have hc : (c i).val + 1 ≤ (c j).val := hij
  have hcr : ((c i).val:ℝ) + 1 ≤ ((c j).val:ℝ) := by exact_mod_cast hc
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  exact (h i).2.trans_le ((div_le_div_of_nonneg_right hcr hmr.le).trans (h j).1)

/-- Expand the quadratic form of any bilinear map on a finite linear combination. -/
theorem bilinear_sum_expansion {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : ι → V) (z : ι → ℝ) :
    B (∑ i, z i • e i) (∑ j, z j • e j) =
      ∑ i, ∑ j, z i * z j * B (e i) (e j) := by
  rw [map_sum B, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Compression of a positive bilinear form by arbitrary finite test vectors is PSD. -/
theorem psd_finite_compression {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u, 0 ≤ B u u)
    (e : ι → V) (z : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * z j * B (e i) (e j) := by
  rw [← bilinear_sum_expansion]
  exact hB _

/-- Subtracting the independence part from a normalized PSD bilinear copula
form remains PSD, using the constant vector e and marginal functional L. -/
theorem centered_bilinear_psd {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (e : V)
    (hB : ∀ u, 0 ≤ B u u) (hSym : ∀ u v, B u v = B v u)
    (he : ∀ u, B u e = L u) (hL : L e=1) (u : V) :
    0 ≤ B u u - (L u)^2 := by
  have h := hB (u - (L u) • e)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [he u, hSym e u, he u, he e, hL] at h
  linarith

/-- Finite centered matrix of any symmetric PSD copula form is PSD. -/
theorem centered_finite_compression {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (e₀ : V)
    (hB : ∀ u, 0 ≤ B u u) (hSym : ∀ u v, B u v = B v u)
    (he : ∀ u, B u e₀ = L u) (hL : L e₀=1)
    (e : ι → V) (z : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * z j * (B (e i) (e j) - L (e i) * L (e j)) := by
  have h := centered_bilinear_psd B L e₀ hB hSym he hL (∑ i, z i • e i)
  rw [bilinear_sum_expansion] at h
  simp only [map_sum, map_smul, smul_eq_mul, pow_two] at h
  rw [Finset.sum_mul_sum] at h
  have heq :
      (∑ i, ∑ j, z i * z j * (B (e i) (e j) - L (e i)*L (e j))) =
        (∑ i, ∑ j, z i * z j * B (e i) (e j)) -
          (∑ i, ∑ j, (z i * L (e i))*(z j * L (e j))) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact h

/-- A grid cut sees only a point's half-open cell label. -/
theorem grid_cut_iff {m : ℕ} (hm : 0<m) (x : ℝ) (c : Fin m) (i : ℤ)
    (h : (c.val:ℝ)/(m:ℝ) ≤ x ∧ x < ((c.val:ℝ)+1)/(m:ℝ)) :
    x < (i:ℝ)/(m:ℝ) ↔ (c.val:ℤ) < i := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · intro hcut
    have hc : (c.val:ℝ)/(m:ℝ) < (i:ℝ)/(m:ℝ) := h.1.trans_lt hcut
    have hcast : (c.val:ℝ) < (i:ℝ) := (div_lt_div_iff_of_pos_right hmr).mp hc
    exact_mod_cast hcast
  · intro hi
    have hi' : (c.val:ℤ)+1 ≤ i := hi
    have hcast : (c.val:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hi'
    exact h.2.trans_le (div_le_div_of_nonneg_right hcast hmr.le)

def strictCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (x y : ℝ) : ℝ :=
  μ.real {ω | X ω < x ∧ Y ω < y}

/-- Common cell labels imply exact CDF agreement at every grid point. -/
theorem common_labels_cdf_agreement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (hm : 0<m)
    (X Y X' Y' : Ω → ℝ) (a b : Ω → Fin m)
    (hX : ∀ ω, ((a ω).val:ℝ)/(m:ℝ) ≤ X ω ∧ X ω < (((a ω).val:ℝ)+1)/(m:ℝ))
    (hX' : ∀ ω, ((a ω).val:ℝ)/(m:ℝ) ≤ X' ω ∧ X' ω < (((a ω).val:ℝ)+1)/(m:ℝ))
    (hY : ∀ ω, ((b ω).val:ℝ)/(m:ℝ) ≤ Y ω ∧ Y ω < (((b ω).val:ℝ)+1)/(m:ℝ))
    (hY' : ∀ ω, ((b ω).val:ℝ)/(m:ℝ) ≤ Y' ω ∧ Y' ω < (((b ω).val:ℝ)+1)/(m:ℝ))
    (i j : ℤ) :
    strictCDF μ X Y ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)) =
      strictCDF μ X' Y' ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)) := by
  unfold strictCDF
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  exact and_congr ((grid_cut_iff hm _ _ _ (hX ω)).trans (grid_cut_iff hm _ _ _ (hX' ω)).symm)
    ((grid_cut_iff hm _ _ _ (hY ω)).trans (grid_cut_iff hm _ _ _ (hY' ω)).symm)

/-- CDF membership changes only when a threshold crosses the sample value. -/
theorem cutoff_iff_outside_interval (v x u : ℝ)
    (h : ¬ (min x u ≤ v ∧ v < max x u)) : v < x ↔ v < u := by
  rcases le_total x u with hxu | hux
  · rw [min_eq_left hxu, max_eq_right hxu] at h
    exact ⟨fun vx => vx.trans_le hxu, fun vu => lt_of_not_ge (fun xv => h ⟨xv,vu⟩)⟩
  · rw [min_eq_right hux, max_eq_left hux] at h
    exact ⟨fun vx => lt_of_not_ge (fun uv => h ⟨uv,vx⟩), fun vu => vu.trans_le hux⟩

/-- Uniform marginals give the ℓ¹ Lipschitz bound for the actual bivariate CDF;
only interval probabilities are needed (no density assumption). -/
theorem strictCDF_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a) :
    SquareLipschitz (strictCDF μ X Y) := by
  intro x y u v hx hy hu hv
  let Badx := {ω | min x u ≤ X ω ∧ X ω < max x u}
  let Bady := {ω | min y v ≤ Y ω ∧ Y ω < max y v}
  have hxμ : μ.real Badx = |x-u| := by
    rcases le_total x u with h | h
    · simp only [Badx,min_eq_left h,max_eq_right h]
      rw [hX x u hx hu h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · simp only [Badx,min_eq_right h,max_eq_left h]
      rw [hX u x hu hx h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hyμ : μ.real Bady = |y-v| := by
    rcases le_total y v with h | h
    · simp only [Bady,min_eq_left h,max_eq_right h]
      rw [hY y v hy hv h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · simp only [Bady,min_eq_right h,max_eq_left h]
      rw [hY v y hv hy h, abs_of_nonneg (sub_nonneg.mpr h)]
  unfold strictCDF
  refine (event_error μ _ _ (Badx ∪ Bady) ?_).trans ?_
  · intro ω hw
    have hnx : ¬ (min x u ≤ X ω ∧ X ω < max x u) := fun h => hw (Or.inl h)
    have hny : ¬ (min y v ≤ Y ω ∧ Y ω < max y v) := fun h => hw (Or.inr h)
    exact and_congr (cutoff_iff_outside_interval _ _ _ hnx) (cutoff_iff_outside_interval _ _ _ hny)
  · rw [← hxμ,← hyμ]
    exact measureReal_union_le _ _

/-- On any probability space supported in the unit square, the uniform CDF
estimate yields an 8/m bound on the integrated squared copula discrepancy. -/
theorem integrated_discrepancy_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (hm : 0<m)
    (X Y : Ω → ℝ) (hx : ∀ ω, X ω ∈ Set.Icc 0 1) (hy : ∀ ω, Y ω ∈ Set.Icc 0 1)
    (F G : ℝ → ℝ → ℝ) (hF : SquareLipschitz F) (hG : SquareLipschitz G)
    (hrF : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1)
    (hrG : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → G x y ∈ Set.Icc 0 1)
    (hagree : ∀ i j : ℤ, ((i:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 →
      ((j:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 →
      F ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)) = G ((i:ℝ)/(m:ℝ)) ((j:ℝ)/(m:ℝ)))
    (hif : Integrable (fun ω => (F (X ω) (Y ω)-X ω*Y ω)^2) μ)
    (hig : Integrable (fun ω => (G (X ω) (Y ω)-X ω*Y ω)^2) μ) :
    |(∫ ω, (F (X ω) (Y ω)-X ω*Y ω)^2 ∂μ) -
      (∫ ω, (G (X ω) (Y ω)-X ω*Y ω)^2 ∂μ)| ≤ 8/(m:ℝ) := by
  have hpoint (ω : Ω) :
      |(F (X ω) (Y ω)-X ω*Y ω)^2 - (G (X ω) (Y ω)-X ω*Y ω)^2| ≤ 8/(m:ℝ) := by
    have hq : X ω * Y ω ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact mul_nonneg (hx ω).1 (hy ω).1
      · nlinarith [(hx ω).1,(hx ω).2,(hy ω).1,(hy ω).2,
                   mul_nonneg (sub_nonneg.mpr (hx ω).2) (hy ω).1]
    have he := squared_discrepancy_error _ _ _ (4/(m:ℝ)) (hrF _ _ (hx ω) (hy ω))
      (hrG _ _ (hx ω) (hy ω)) hq
      (checkerboard_uniform_error m hm F G hF hG hagree (hx ω) (hy ω))
    exact he.trans (by ring_nf; exact le_rfl)
  have h := integral_error μ hif hig (8/(m:ℝ)) hpoint
  simpa [measureReal_def, measure_univ] using h

/-- Combine the exact finite inequalities with the quantitative approximation
errors (probability ≤6/m, squared discrepancy ≤8/m) to pass to the limit. -/
theorem sharp18_checkerboard_limit (p R : ℕ → ℝ) (p₀ R₀ : ℝ)
    (hp : ∀ n : ℕ, 1≤n → |p n-p₀| ≤ 6/(n:ℝ))
    (hR : ∀ n : ℕ, 1≤n → |R n-R₀| ≤ 8/(n:ℝ))
    (hineq : ∀ n : ℕ, 1≤n → 1/3+18*R n ≤ p n) :
    1/3+18*R₀ ≤ p₀ := by
  have hp' := tendsto_of_inverse_error p p₀ 6 hp
  have hR' := tendsto_of_inverse_error R R₀ 8 hR
  have hleft : Tendsto (fun n => 1/3+18*R n) atTop (𝓝 (1/3+18*R₀)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hR')
  apply le_of_tendsto_of_tendsto hleft hp'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hineq n hn

end VoyagerCheckerboard
#print axioms VoyagerCheckerboard.checkerboard_uniform_error
#print axioms VoyagerCheckerboard.extreme_coupling_error
#print axioms VoyagerCheckerboard.centered_finite_compression
#print axioms VoyagerCheckerboard.common_labels_cdf_agreement
#print axioms VoyagerCheckerboard.strictCDF_lipschitz
#print axioms VoyagerCheckerboard.integrated_discrepancy_error
#print axioms VoyagerCheckerboard.sharp18_checkerboard_limit
