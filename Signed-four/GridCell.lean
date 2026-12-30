import MixedInterface
import NSDGridLimit
open MeasureTheory Filter Topology
open scoped BigOperators Interval
namespace SignedFour.Bridge
open PSDWedge FourPointNSDGrid VoyagerCheckerboard
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {m : ℕ}

/- Adapted from PSDWedge.prefix_cell_error. The comparison point may
   be anywhere in the closed cell, independently of s,t. -/
lemma prefix_linear_error {m : ℕ} (hm : 0<m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ k l, 0 ≤ P k l)
    (F : ℝ → ℝ → ℝ)
    (hprefix : ∀ u v : ℕ, u≤m → v≤m →
      gridPrefix P u v = F ((u:ℝ)/(m:ℝ)) ((v:ℝ)/(m:ℝ)))
    (hmono : ∀ x y u v : ℝ, x≤u → y≤v → F x y≤F u v)
    (hLip : ∀ x y u v : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |F x y-F u v|≤|x-u|+|y-v|)
    (hRange : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1)
    (i j : Fin m) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (x y : ℝ) (xx : x ∈ Set.Icc (0:ℝ) 1) (yy : y ∈ Set.Icc (0:ℝ) 1)
    (hxi : (i.val:ℝ)/m ≤ x ∧ x ≤ ((i.val:ℝ)+1)/m)
    (hyj : (j.val:ℝ)/m ≤ y ∧ y ≤ ((j.val:ℝ)+1)/m) :
    |cdfCell (fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) i j s t| ≤ 1 ∧
    |cdfCell (fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) i j s t - (F x y-x*y)| ≤ 4/(m:ℝ) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hx0 : ((i.val:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 := by
    simpa [cellCoord] using cellCoord_mem hm i (s:=0) (by norm_num)
  have hy0 : ((j.val:ℝ)/(m:ℝ)) ∈ Set.Icc 0 1 := by
    simpa [cellCoord] using cellCoord_mem hm j (s:=0) (by norm_num)
  have hx1 : (((i.val:ℝ)+1)/(m:ℝ)) ∈ Set.Icc 0 1 := by
    constructor
    · positivity
    · rw [div_le_one hm']; exact_mod_cast i.isLt
  have hy1 : (((j.val:ℝ)+1)/(m:ℝ)) ∈ Set.Icc 0 1 := by
    constructor
    · positivity
    · rw [div_le_one hm']; exact_mod_cast j.isLt
  have hlow := gridPrefix_le_cdfCell P hP i j hs ht
  rw [hprefix _ _ i.isLt.le j.isLt.le] at hlow
  have hhigh := cdfCell_le_gridPrefix P hP i j hs ht
  rw [hprefix _ _ (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)] at hhigh
  simp only [Nat.cast_succ] at hhigh
  have hF0 := hmono _ _ _ _ hxi.1 hyj.1
  have hF1 := hmono _ _ _ _ hxi.2 hyj.2
  have hdiff := hLip _ _ _ _ hx1 hy1 hx0 hy0
  have hdiff' : F (((i.val:ℝ)+1)/(m:ℝ)) (((j.val:ℝ)+1)/(m:ℝ)) -
      F ((i.val:ℝ)/(m:ℝ)) ((j.val:ℝ)/(m:ℝ)) ≤ 2/(m:ℝ) := by
    have ha : ((i.val:ℝ)/m) ≤ ((i.val:ℝ)+1)/m :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hm'.le
    have hb : ((j.val:ℝ)/m) ≤ ((j.val:ℝ)+1)/m :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hm'.le
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)] at hdiff
    have hh := (le_abs_self _).trans hdiff
    linarith [show (((i.val:ℝ)+1)/m - (i.val:ℝ)/m) + (((j.val:ℝ)+1)/m - (j.val:ℝ)/m) = 2/m by ring]
  have hA : cdfCell P i j s t ∈ Set.Icc 0 1 :=
    ⟨(hRange _ _ hx0 hy0).1.trans hlow, hhigh.trans (hRange _ _ hx1 hy1).2⟩
  have hx := cellCoord_mem hm i hs
  have hy := cellCoord_mem hm j ht
  have hq : cellCoord m i.val s * cellCoord m j.val t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, by linarith [mul_le_mul hx.2 hy.2 hy.1 zero_le_one]⟩
  have dx := cellCoord_bounds hm i hs
  have dy := cellCoord_bounds hm j ht
  have px : |cellCoord m i.val s-x| ≤ 1/(m:ℝ) := by
    rw [add_div] at dx hxi
    exact abs_le.mpr ⟨by linarith [dx.1,hxi.2],by linarith [dx.2,hxi.1]⟩
  have py : |cellCoord m j.val t-y| ≤ 1/(m:ℝ) := by
    rw [add_div] at dy hyj
    exact abs_le.mpr ⟨by linarith [dy.1,hyj.2],by linarith [dy.2,hyj.1]⟩
  have p := mul_le_mul px (show |cellCoord m j.val t| ≤ 1 by
    rw [abs_of_nonneg hy.1]; exact hy.2) (abs_nonneg _) (by positivity)
  have q := mul_le_mul py (show |x| ≤ 1 by
    rw [abs_of_nonneg xx.1]; exact xx.2) (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one] at p q
  rw [cdfCell_sub_independent]
  constructor
  · exact abs_le.mpr ⟨by linarith [hA.1,hq.2],by linarith [hA.2,hq.1]⟩
  · have pc := abs_le.mp p
    have qc := abs_le.mp q
    rw [abs_le]
    have hp : -(2/(m:ℝ)) ≤ cellCoord m i.val s * cellCoord m j.val t - x*y ∧
        cellCoord m i.val s * cellCoord m j.val t - x*y ≤ 2/(m:ℝ) := by
      rw [show cellCoord m i.val s * cellCoord m j.val t - x*y =
        (cellCoord m i.val s-x)*cellCoord m j.val t + (cellCoord m j.val t-y)*x by ring]
      constructor
      · calc
          -(2/(m:ℝ)) = -(1/(m:ℝ)) + -(1/(m:ℝ)) := by ring
          _ ≤ _ := add_le_add pc.1 qc.1
      · calc
          _ ≤ 1/(m:ℝ) + 1/(m:ℝ) := add_le_add pc.2 qc.2
          _ = _ := by ring
    have hf : -(2/(m:ℝ)) ≤ cdfCell P i j s t - F x y ∧
        cdfCell P i j s t - F x y ≤ 2/(m:ℝ) := by
      constructor <;> linarith only [hlow,hhigh,hF0,hF1,hdiff']
    rw [show cdfCell P i j s t - cellCoord m i.val s * cellCoord m j.val t - (F x y-x*y) =
      (cdfCell P i j s t - F x y) - (cellCoord m i.val s * cellCoord m j.val t-x*y) by ring]
    constructor
    · calc
        -(4/(m:ℝ)) = -(2/(m:ℝ)) - (2/(m:ℝ)) := by ring
        _ ≤ _ := sub_le_sub hf.1 hp.2
    · calc
        _ ≤ (2/(m:ℝ)) - -(2/(m:ℝ)) := sub_le_sub hf.2 hp.1
        _ = _ := by ring

def actualQ (μ : Measure Ω) (X Y : Ω → ℝ) {m : ℕ} (hm : 0<m) :
    Matrix (Fin m) (Fin m) ℝ := fun i j =>
  cellMass μ (gridLabel hm ∘ X) (gridLabel hm ∘ Y) i j - (m:ℝ)⁻¹*(m:ℝ)⁻¹

lemma labels_meas (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m) (i j : Fin m) :
    MeasurableSet {z | (gridLabel hm ∘ X) z=i ∧ (gridLabel hm ∘ Y) z=j} :=
  ((gridLabel_measurable hm).comp hx.meas (measurableSet_singleton i)).inter
    ((gridLabel_measurable hm).comp hy.meas (measurableSet_singleton j))

lemma actual_cell (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m)
    (i j : Fin m) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    {x y : ℝ} (xx : x ∈ Set.Icc 0 1) (yy : y ∈ Set.Icc 0 1)
    (hxi : (i.val:ℝ)/m ≤ x ∧ x ≤ ((i.val:ℝ)+1)/m)
    (hyj : (j.val:ℝ)/m ≤ y ∧ y ≤ ((j.val:ℝ)+1)/m) :
    |cdfCell (actualQ μ X Y hm) i j s t| ≤ 1 ∧
    |cdfCell (actualQ μ X Y hm) i j s t - D μ X Y x y| ≤ 4/(m:ℝ) := by
  let a := gridLabel hm ∘ X
  let b := gridLabel hm ∘ Y
  exact prefix_linear_error hm (cellMass μ a b) (fun _ _ => measureReal_nonneg)
    (strictCDF μ X Y) (fun u v _ _ => cellMass_gridPrefix hm μ X Y a b
      (fun z => gridLabel_bounds hm (hx.mem z)) (fun z => gridLabel_bounds hm (hy.mem z))
      (labels_meas hx hy hm) u v) (copulaCDF_mono μ X Y)
    (strictCDF_lipschitz μ X Y hx.law hy.law)
    (fun _ _ _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩) i j hs ht x y xx yy hxi hyj

lemma D_abs (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : |D μ X Y x y| ≤ 1 := by
  have h : strictCDF μ X Y x y ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  unfold D
  exact abs_le.mpr ⟨by linarith [h.1,mul_le_mul hx.2 hy.2 hy.1 zero_le_one],
    by linarith [h.2,mul_nonneg hx.1 hy.1]⟩

lemma square_error {x y k : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x-y| ≤ k) :
    |x^2-y^2| ≤ 2*k := by
  rw [sq_sub_sq,abs_mul]
  have a := (abs_add_le x y).trans (add_le_add hx hy)
  have z := mul_le_mul h a (abs_nonneg _) ((abs_nonneg _).trans h)
  nlinarith only [z]

lemma avg_error (hm : 0<m) (f g : Fin m → ℝ) (k : ℝ)
    (h : ∀ i, |f i-g i| ≤ k) :
    |(∑ i, (m:ℝ)⁻¹*f i)-(∑ i, (m:ℝ)⁻¹*g i)| ≤ k := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (m:ℝ)⁻¹*k := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = k := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have nz : (m:ℝ) ≠ 0 := by positivity
      rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul]

lemma actual_gram (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y) (hm : 0<m) :
    ∃ v : Fin m → Fin m → ℝ, (∀ a, ∑ i, v a i = 0) ∧
      (∀ i, ∑ a, (v a i)^2 ≤ ((m:ℝ)⁻¹)^2) ∧
      (∀ i j, actualQ μ X Y hm i j = -(∑ a, v a i*v a j)) := by
  obtain ⟨v,hv,he,hb⟩ := copula_grid_nsd_gram μ X Y hx.meas hy.meas
    hx.mem hy.mem hx.law hy.law hs hn hm
  refine ⟨v,hv,hb,?_⟩
  intro i j
  unfold actualQ
  rw [he]
  ring

#print axioms actual_cell
#print axioms actual_gram
end
end SignedFour.Bridge
