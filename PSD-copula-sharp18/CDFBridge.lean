import PSDWedge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
open scoped BigOperators
open scoped Interval

namespace PSDWedge
noncomputable section

def cellCoord (m i : ℕ) (s : ℝ) : ℝ := (m:ℝ)⁻¹*s + (i:ℝ)/(m:ℝ)

lemma interval_grid_integral (m : ℕ) (hm : 0<m) (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x) =
      ∑ i : Fin m, (m:ℝ)⁻¹ * (∫ s in (0:ℝ)..1, f (cellCoord m i.val s)) := by
  have heq (i : ℕ) :
      (m:ℝ)⁻¹ * (∫ s in (0:ℝ)..1, f (cellCoord m i s)) =
        ∫ x in ((i:ℝ)/(m:ℝ))..(((i+1:ℕ):ℝ)/(m:ℝ)), f x := by
    unfold cellCoord
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add]
    norm_num [Nat.cast_add, div_eq_mul_inv]
    congr 1
    ring
  simp_rw [heq]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∫ x in ((i:ℝ)/(m:ℝ))..(((i+1:ℕ):ℝ)/(m:ℝ)), f x) m, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)/(m:ℝ))]
  · simp [Nat.ne_of_gt hm]
  · intro k hk
    exact hf.intervalIntegrable _ _

lemma square_grid_integral (m : ℕ) (hm : 0<m) (f : ℝ→ℝ→ℝ)
    (hf : Continuous f.uncurry) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) =
      ∑ i : Fin m, ∑ j : Fin m, ((m:ℝ)⁻¹)*((m:ℝ)⁻¹) *
        (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, f (cellCoord m i.val s) (cellCoord m j.val t)) := by
  rw [interval_grid_integral m hm _ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1)]
  apply Finset.sum_congr rfl; intro i _
  have hj (s : ℝ) := interval_grid_integral m hm (f (cellCoord m i.val s)) (hf.uncurry_left _)
  simp_rw [hj]
  rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
  · apply Finset.sum_congr rfl; intro j _
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => f (cellCoord m i.val p.1) (cellCoord m j.val p.2))
    exact hf.comp (show Continuous (fun p : ℝ × ℝ => (cellCoord m i.val p.1, cellCoord m j.val p.2)) from by unfold cellCoord; fun_prop)

def gridPrefix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u v : ℕ) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin m, if k.val < u ∧ l.val < v then P k l else 0

lemma cellCoord_bounds {m : ℕ} (hm : 0<m) (i : Fin m) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) :
    (i.val:ℝ)/(m:ℝ) ≤ cellCoord m i.val s ∧
    cellCoord m i.val s ≤ ((i.val:ℝ)+1)/(m:ℝ) := by
  unfold cellCoord
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hm'.le) hs.1)
  · rw [add_div, one_div]
    linarith [mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hm'.le)]

lemma cellCoord_mem {m : ℕ} (hm : 0<m) (i : Fin m) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) : cellCoord m i.val s ∈ Set.Icc 0 1 := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have h := cellCoord_bounds hm i hs
  refine ⟨(div_nonneg (Nat.cast_nonneg _) hm'.le).trans h.1, h.2.trans ?_⟩
  rw [div_le_one hm']
  exact_mod_cast i.isLt

lemma gridPrefix_le_cdfCell {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ k l, 0 ≤ P k l) (i j : Fin m) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    gridPrefix P i.val j.val ≤ cdfCell P i j s t := by
  unfold gridPrefix cdfCell
  apply Finset.sum_le_sum; intro k _
  apply Finset.sum_le_sum; intro l _
  by_cases hk : k.val < i.val <;> by_cases hl : l.val < j.val
  · have hne : k ≠ i := fun h => by subst k; omega
    have hne' : l ≠ j := fun h => by subst l; omega
    simp [stepWeight, hk, hl, hne, hne']
  all_goals
    simp only [hk, hl, and_false, false_and, if_false]
    apply mul_nonneg (mul_nonneg (hP k l) _) _
    all_goals
      unfold stepWeight
      split <;> split <;> simp_all [hs.1, ht.1]

lemma cdfCell_le_gridPrefix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ k l, 0 ≤ P k l) (i j : Fin m) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    cdfCell P i j s t ≤ gridPrefix P (i.val+1) (j.val+1) := by
  unfold gridPrefix cdfCell
  apply Finset.sum_le_sum; intro k _
  apply Finset.sum_le_sum; intro l _
  by_cases hk : k.val < i.val+1 <;> by_cases hl : l.val < j.val+1
  · simp only [hk, hl, and_self, if_true]
    have hw (a b : Fin m) (r : ℝ) (hr : r ∈ Set.Icc 0 1) : stepWeight a b r ∈ Set.Icc 0 1 := by
      unfold stepWeight
      by_cases h : b.val<a.val
      · have hne : b ≠ a := fun hb => by subst b; omega
        simp [h,hne]
      · by_cases he : b=a <;> simp [h,he,hr]
    calc
      P k l * stepWeight i k s * stepWeight j l t ≤ P k l * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hw i k s hs).2 (hP k l))
          (hw j l t ht).2 (hw j l t ht).1 (by simpa using hP k l)
      _ = _ := by ring
  · have hn : ¬ l.val < j.val := by omega
    have he : l ≠ j := fun h => by subst l; omega
    simp [hk,hl,stepWeight,hn,he]
  · have hn : ¬ k.val < i.val := by omega
    have he : k ≠ i := fun h => by subst k; omega
    simp [hk,hl,stepWeight,hn,he]
  · have hn : ¬ k.val < i.val := by omega
    have he : k ≠ i := fun h => by subst k; omega
    simp [hk,hl,stepWeight,hn,he]

lemma massPrefix_const {m : ℕ} (i : Fin m) (r : ℝ) :
    massPrefix (fun _ : Fin m => r) i = (i.val:ℝ)*r := by
  unfold massPrefix
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < i.val then r else 0) m, ← Finset.sum_filter]
  have h : (Finset.range m).filter (fun k => k < i.val) = Finset.range i.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h]
  simp [nsmul_eq_mul]

lemma cdfCell_sub_independent {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (s t : ℝ) :
    cdfCell (fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) i j s t =
      cdfCell P i j s t - cellCoord m i.val s * cellCoord m j.val t := by
  unfold cdfCell
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  calc
    _ = (∑ k : Fin m, (m:ℝ)⁻¹ * stepWeight i k s) *
        (∑ l : Fin m, (m:ℝ)⁻¹ * stepWeight j l t) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      ring
    _ = _ := by
      rw [step_pairing (fun _ : Fin m => (m:ℝ)⁻¹), step_pairing (fun _ : Fin m => (m:ℝ)⁻¹)]
      unfold cellPrimitive cellCoord
      rw [massPrefix_const, massPrefix_const]
      simp only [div_eq_mul_inv]
      ring

lemma prefix_cell_error {m : ℕ} (hm : 0<m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ k l, 0 ≤ P k l)
    (F : ℝ → ℝ → ℝ)
    (hprefix : ∀ u v : ℕ, u≤m → v≤m →
      gridPrefix P u v = F ((u:ℝ)/(m:ℝ)) ((v:ℝ)/(m:ℝ)))
    (hmono : ∀ x y u v : ℝ, x≤u → y≤v → F x y≤F u v)
    (hLip : ∀ x y u v : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |F x y-F u v|≤|x-u|+|y-v|)
    (hRange : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1)
    (i j : Fin m) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    |(cdfCell (fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) i j s t)^2 -
      (F (cellCoord m i.val s) (cellCoord m j.val t) -
        cellCoord m i.val s * cellCoord m j.val t)^2| ≤ 4/(m:ℝ) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hxi := cellCoord_bounds hm i hs
  have hyj := cellCoord_bounds hm j ht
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
  have hB := hRange _ _ hx hy
  have hq : cellCoord m i.val s * cellCoord m j.val t ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hx.1 hy.1, by nlinarith [mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0:ℝ)≤1)]⟩
  have hd : |cdfCell P i j s t - F (cellCoord m i.val s) (cellCoord m j.val t)|≤2/(m:ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hab : |cdfCell P i j s t + F (cellCoord m i.val s) (cellCoord m j.val t) -
    2*(cellCoord m i.val s * cellCoord m j.val t)|≤2 := by
    rw [abs_le]
    constructor <;> linarith [hA.1,hA.2,hB.1,hB.2,hq.1,hq.2]
  rw [cdfCell_sub_independent]
  rw [show (cdfCell P i j s t - cellCoord m i.val s * cellCoord m j.val t)^2 -
    (F (cellCoord m i.val s) (cellCoord m j.val t) - cellCoord m i.val s * cellCoord m j.val t)^2 =
    (cdfCell P i j s t - F (cellCoord m i.val s) (cellCoord m j.val t)) *
    (cdfCell P i j s t + F (cellCoord m i.val s) (cellCoord m j.val t) -
    2*(cellCoord m i.val s * cellCoord m j.val t)) by ring, abs_mul]
  calc
    _ ≤ (2/(m:ℝ))*2 := mul_le_mul hd hab (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma unit_interval_error (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (K : ℝ) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x-g x|≤K) :
    |(∫ x in (0:ℝ)..1, f x)-(∫ x in (0:ℝ)..1, g x)|≤K := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
  calc
    _ ≤ ∫ x in (0:ℝ)..1, K := intervalIntegral.integral_mono_on (by norm_num)
      ((hf.sub hg).abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) h
    _ = _ := by simp

lemma unit_square_error (f g : ℝ→ℝ→ℝ)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) (K : ℝ)
    (h : ∀ x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |f x y-g x y|≤K) :
    |(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y)-
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, g x y)|≤K := by
  apply unit_interval_error _ _ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1)
  intro x hx
  exact unit_interval_error _ _ (hf.uncurry_left _) (hg.uncurry_left _) K (fun y hy => h x y hx hy)

lemma cdfCell_continuous {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Continuous (fun p : ℝ × ℝ => cdfCell P i j p.1 p.2) := by
  unfold cdfCell stepWeight
  apply continuous_finset_sum; intro k _
  apply continuous_finset_sum; intro l _
  split <;> split <;> split <;> split <;> fun_prop

theorem finite_cdf_integral_error {m : ℕ} (hm : 0<m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ k l, 0 ≤ P k l)
    (F : ℝ → ℝ → ℝ) (hF : Continuous F.uncurry)
    (hprefix : ∀ u v : ℕ, u≤m → v≤m →
      gridPrefix P u v = F ((u:ℝ)/(m:ℝ)) ((v:ℝ)/(m:ℝ)))
    (hmono : ∀ x y u v : ℝ, x≤u → y≤v → F x y≤F u v)
    (hLip : ∀ x y u v : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |F x y-F u v|≤|x-u|+|y-v|)
    (hRange : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1) :
    |cdfCellL2Sq (fun _ : Fin m => (m:ℝ)⁻¹) (fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹) -
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (F x y-x*y)^2)| ≤ 4/(m:ℝ) := by
  let Q : Matrix (Fin m) (Fin m) ℝ := fun k l => P k l-(m:ℝ)⁻¹*(m:ℝ)⁻¹
  have hf : Continuous (fun (p : ℝ×ℝ) => (F p.1 p.2-p.1*p.2)^2) :=
    (hF.sub (continuous_fst.mul continuous_snd)).pow _
  rw [square_grid_integral m hm (fun x y => (F x y-x*y)^2) hf]
  unfold cdfCellL2Sq
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell (i j : Fin m) :
      |(∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, (cdfCell Q i j s t)^2) -
        (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
          (F (cellCoord m i.val s) (cellCoord m j.val t)-
            cellCoord m i.val s*cellCoord m j.val t)^2)| ≤ 4/(m:ℝ) := by
    apply unit_square_error
    · exact (cdfCell_continuous Q i j).pow _
    · exact hf.comp (show Continuous (fun p : ℝ × ℝ => (cellCoord m i.val p.1, cellCoord m j.val p.2)) from by unfold cellCoord; fun_prop)
    · intro s t hs ht
      exact prefix_cell_error hm P hP F hprefix hmono hLip hRange i j hs ht
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((m:ℝ)⁻¹)*((m:ℝ)⁻¹)*(4/(m:ℝ)) := by
      apply Finset.sum_le_sum; intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
      exact mul_le_mul_of_nonneg_left (hcell i j) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
      field_simp
      ring

#print axioms finite_cdf_integral_error
end
end PSDWedge

