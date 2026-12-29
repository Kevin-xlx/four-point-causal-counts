import CDFBridge
import CheckerboardLimit
open MeasureTheory
open scoped BigOperators
open scoped Interval
open scoped ENNReal
namespace PSDWedge
open VoyagerCheckerboard
noncomputable section

def cut01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma cut01_mem (x : ℝ) : cut01 x ∈ Set.Icc 0 1 := by
  unfold cut01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma cut01_lipschitz : LipschitzWith 1 cut01 := by
  exact ((LipschitzWith.id.min_const (1:ℝ)).const_max 0)

lemma strictCDF_cut_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω→ℝ) (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (x y : ℝ) :
    strictCDF μ X Y x y = strictCDF μ X Y (cut01 x) (cut01 y) := by
  unfold strictCDF
  congr 1
  ext ω
  have hcut (r v : ℝ) (hr : r ∈ Set.Ico 0 1) : r<v ↔ r<cut01 v := by
    unfold cut01
    rcases le_total v 0 with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h)]
      constructor <;> (intro ht; linarith [hr.1])
    · rcases le_total v 1 with h' | h'
      · rw [min_eq_left h', max_eq_right h]
      · rw [min_eq_right h', max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
        constructor <;> (intro ht; linarith [hr.2])
  exact and_congr (hcut _ _ (hx ω)) (hcut _ _ (hy ω))

lemma copulaCDF_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hx : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a) :
    Continuous (strictCDF μ X Y).uncurry := by
  apply LipschitzWith.continuous (K := 2)
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simp only [Function.uncurry, Real.dist_eq, Prod.dist_eq, NNReal.coe_ofNat]
  rw [strictCDF_cut_eq μ X Y hx hy p.1 p.2, strictCDF_cut_eq μ X Y hx hy q.1 q.2]
  have h := strictCDF_lipschitz μ X Y hX hY _ _ _ _
    (cut01_mem p.1) (cut01_mem p.2) (cut01_mem q.1) (cut01_mem q.2)
  have hp := cut01_lipschitz.dist_le_mul p.1 q.1
  have hq := cut01_lipschitz.dist_le_mul p.2 q.2
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hp hq
  exact h.trans (by linarith [le_max_left |p.1-q.1| |p.2-q.2|, le_max_right |p.1-q.1| |p.2-q.2|])

lemma copulaCDF_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (x y u v : ℝ)
    (hx : x≤u) (hy : y≤v) : strictCDF μ X Y x y≤strictCDF μ X Y u v := by
  apply measureReal_mono
  · intro ω hw
    exact ⟨hw.1.trans_le hx, hw.2.trans_le hy⟩
  · exact measure_ne_top _ _

def cellMass {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω)
    (a b : Ω→Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => μ.real {ω | a ω=i ∧ b ω=j}

lemma cellMass_gridPrefix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0<m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (a b : Ω→Fin m)
    (ha : ∀ ω, ((a ω).val:ℝ)/(m:ℝ) ≤ X ω ∧ X ω < (((a ω).val:ℝ)+1)/(m:ℝ))
    (hb : ∀ ω, ((b ω).val:ℝ)/(m:ℝ) ≤ Y ω ∧ Y ω < (((b ω).val:ℝ)+1)/(m:ℝ))
    (hmeas : ∀ i j, MeasurableSet {ω | a ω=i ∧ b ω=j})
    (u v : ℕ) :
    gridPrefix (cellMass μ a b) u v =
      strictCDF μ X Y ((u:ℝ)/(m:ℝ)) ((v:ℝ)/(m:ℝ)) := by
  classical
  unfold gridPrefix
  rw [← Fintype.sum_prod_type (fun p : Fin m × Fin m => if p.1.val<u ∧ p.2.val<v then cellMass μ a b p.1 p.2 else 0), ← Finset.sum_filter]
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val<u ∧ p.2.val<v)
  let E (p : Fin m × Fin m) := {ω | a ω=p.1 ∧ b ω=p.2}
  change (∑ p ∈ S, μ.real (E p)) = _
  have hd : Set.PairwiseDisjoint (↑S : Set (Fin m × Fin m)) E := by
    intro i hi j hj hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro ω hwi hwj
    exact hij (Prod.ext (hwi.1.symm.trans hwj.1) (hwi.2.symm.trans hwj.2))
  rw [← measureReal_biUnion_finset hd (fun p _ => hmeas p.1 p.2)]
  unfold strictCDF
  congr 1
  ext ω
  simp only [S, E, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  have hu : X ω < (u:ℝ)/(m:ℝ) ↔ (a ω).val<u := by
    simpa using grid_cut_iff hm (X ω) (a ω) (u:ℤ) (ha ω)
  have hv : Y ω < (v:ℝ)/(m:ℝ) ↔ (b ω).val<v := by
    simpa using grid_cut_iff hm (Y ω) (b ω) (v:ℤ) (hb ω)
  rw [hu,hv]
  constructor
  · rintro ⟨p,hp,hap,hbp⟩
    simpa [hap,hbp] using hp
  · intro h
    exact ⟨(a ω,b ω),h,rfl,rfl⟩

theorem copula_cdf_error {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0<m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (a b : Ω→Fin m)
    (ha : ∀ ω, ((a ω).val:ℝ)/(m:ℝ) ≤ X ω ∧ X ω < (((a ω).val:ℝ)+1)/(m:ℝ))
    (hb : ∀ ω, ((b ω).val:ℝ)/(m:ℝ) ≤ Y ω ∧ Y ω < (((b ω).val:ℝ)+1)/(m:ℝ))
    (hmeas : ∀ i j, MeasurableSet {ω | a ω=i ∧ b ω=j}) :
    |cdfCellL2Sq (fun _ : Fin m => (m:ℝ)⁻¹) (fun k l => cellMass μ a b k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) -
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (strictCDF μ X Y x y-x*y)^2)| ≤ 4/(m:ℝ) := by
  apply finite_cdf_integral_error hm _ (fun k l => measureReal_nonneg) _
    (copulaCDF_continuous μ X Y hx hy hX hY)
  · exact fun u v _ _ => cellMass_gridPrefix hm μ X Y a b ha hb hmeas u v
  · exact copulaCDF_mono μ X Y
  · exact strictCDF_lipschitz μ X Y hX hY
  · intro x y hx hy
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

#print axioms copula_cdf_error
end
end PSDWedge

