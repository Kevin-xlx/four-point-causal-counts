import GridTensor
import GridCell
import ActualWedge
open MeasureTheory Filter Topology
open scoped BigOperators Interval
namespace SignedFour.Bridge
open PSDWedge FourPointNSDGrid VoyagerCheckerboard
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {m : ℕ}

open SignMoment VoyagerGridProbability

lemma rectangle_error (hm : 0<m) (f : ℝ → ℝ → ℝ) (K : Fin m → Fin m → ℝ)
    (hf : Continuous f.uncurry) (k : ℝ)
    (h : ∀ (i j : Fin m) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      |f (cellCoord m i.val s) (cellCoord m j.val t) - K i j| ≤ k) :
    |(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) -
      (∑ i, ∑ j, (m:ℝ)⁻¹*(m:ℝ)⁻¹*K i j)| ≤ k := by
  rw [square_grid_integral m hm f hf]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell (i j : Fin m) :
      |(∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
        f (cellCoord m i.val s) (cellCoord m j.val t)) - K i j| ≤ k := by
    have he := unit_square_error (fun s t => f (cellCoord m i.val s) (cellCoord m j.val t))
      (fun _ _ => K i j)
      (hf.comp (show Continuous (fun p : ℝ × ℝ =>
        (cellCoord m i.val p.1,cellCoord m j.val p.2)) from by unfold cellCoord; fun_prop))
      continuous_const k (h i j)
    simpa using he
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (m:ℝ)⁻¹*(m:ℝ)⁻¹*k := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
      exact mul_le_mul_of_nonneg_left (hcell i j) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have nz : (m:ℝ) ≠ 0 := by positivity
      field_simp <;> ring

lemma corner_error (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m) :
    |E μ X Y - cornerEnergy (actualQ μ X Y hm) (m:ℝ)⁻¹| ≤ 8/m := by
  have hd : Continuous (D μ X Y).uncurry :=
    (copulaCDF_continuous μ X Y hx.mem hy.mem hx.law hy.law).sub
      (continuous_fst.mul continuous_snd)
  apply rectangle_error hm (fun x y => D μ X Y x y ^ 2)
    (fun i j => (cdfCell (actualQ μ X Y hm) i j 0 0)^2) (hd.pow 2)
  intro i j s t hs ht
  have xx := cellCoord_mem hm i hs
  have yy := cellCoord_mem hm j ht
  have a := actual_cell hx hy hm i j (s:=0) (t:=0) (by norm_num) (by norm_num)
    xx yy (cellCoord_bounds hm i hs) (cellCoord_bounds hm j ht)
  rw [abs_sub_comm]
  exact (square_error a.1 (D_abs μ X Y xx yy) a.2).trans (by apply le_of_eq; ring)

lemma ctr_mid (hm : 0<m) (i : Fin m) (x : ℝ)
    (h : (i.val:ℝ)/m ≤ x ∧ x ≤ ((i.val:ℝ)+1)/m) :
    |midC (m:ℝ)⁻¹ i| ≤ 1/2 ∧ |ctr x-midC (m:ℝ)⁻¹ i| ≤ 1/(m:ℝ) := by
  have e : midC (m:ℝ)⁻¹ i = (i.val:ℝ)/m+1/(m:ℝ)/2-1/2 := by
    unfold midC
    ring
  have u : ((i.val:ℝ)+1)/m ≤ 1 := by
    rw [div_le_one (by positivity : (0:ℝ)<m)]
    exact_mod_cast i.isLt
  rw [add_div] at u h
  have z : 0 ≤ (i.val:ℝ)/m := by positivity
  have d : 0 ≤ 1/(m:ℝ) := by positivity
  rw [e]
  unfold ctr
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h.1,h.2]

lemma error_algebra {x y c d u v k : ℝ} (hk : 0 ≤ k)
    (hy : |y| ≤ 1/2) (hc : |c| ≤ 1/2) (hd : |d| ≤ 1/2)
    (hu : |u| ≤ 1) (hx : |x-c| ≤ k) (hz : |y-d| ≤ k) (hv : |v-u| ≤ 4*k) :
    |x*y*u-c*d*v| ≤ 2*k := by
  have a : |(x-c)*y*u| ≤ k*(1/2)*1 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hk) hu (abs_nonneg _) (by positivity)
  have b : |c*(y-d)*u| ≤ 1/2*k*1 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hc hz (abs_nonneg _) (by norm_num)) hu (abs_nonneg _) (by positivity)
  have e : |c*d*(v-u)| ≤ 1/2*(1/2)*(4*k) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hc hd (abs_nonneg _) (by norm_num)) hv (abs_nonneg _) (by positivity)
  rw [abs_le] at a b e ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e.1,e.2]

lemma mix_point (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m)
    (i j : Fin m) {x y : ℝ} (xx : x ∈ Set.Icc 0 1) (yy : y ∈ Set.Icc 0 1)
    (hxi : (i.val:ℝ)/m ≤ x ∧ x ≤ ((i.val:ℝ)+1)/m)
    (hyj : (j.val:ℝ)/m ≤ y ∧ y ≤ ((j.val:ℝ)+1)/m) :
    |ctr x*ctr y*D μ X Y x y - mixK (actualQ μ X Y hm) (m:ℝ)⁻¹ i j| ≤ 2/m := by
  have a := actual_cell hx hy hm i j (s:=1/2) (t:=1/2) (by norm_num) (by norm_num)
    xx yy hxi hyj
  have p := ctr_mid hm i x hxi
  have q := ctr_mid hm j y hyj
  have b : |ctr y| ≤ 1/2 := by
    unfold ctr
    exact abs_le.mpr ⟨by linarith [yy.1],by linarith [yy.2]⟩
  unfold mixK
  exact (error_algebra (by positivity) b p.1 q.1 (D_abs μ X Y xx yy) p.2 q.2
    (a.2.trans (by apply le_of_eq; ring))).trans (by apply le_of_eq; ring)

lemma mix_error (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m) :
    |mixB (actualQ μ X Y hm) (m:ℝ)⁻¹ - B μ X Y| ≤ 4/m := by
  let K := mixK (actualQ μ X Y hm) (m:ℝ)⁻¹
  let a := gridLabel hm ∘ X
  let b := gridLabel hm ∘ Y
  let P := cellMass μ a b
  let f := fun x y => ctr x*ctr y*D μ X Y x y
  have hd : Continuous (D μ X Y).uncurry :=
    (copulaCDF_continuous μ X Y hx.mem hy.mem hx.law hy.law).sub
      (continuous_fst.mul continuous_snd)
  have hf : Continuous f.uncurry :=
    ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const)).mul hd
  have ha : |A μ X Y - (∑ i, ∑ j, (m:ℝ)⁻¹*(m:ℝ)⁻¹*K i j)| ≤ 2/m :=
    rectangle_error hm f K hf _ (fun i j s t hs ht => mix_point hx hy hm i j
      (cellCoord_mem hm i hs) (cellCoord_mem hm j ht) (cellCoord_bounds hm i hs)
      (cellCoord_bounds hm j ht))
  have hi : Integrable (fun z => f (X z) (Y z)) μ :=
    small (((ctrM hx).mul (ctrM hy)).mul (devM hx hy))
      (fun z => prod_le (prod_le (ctr_le hx _) (ctr_le hy _)) (dev_le hx hy _))
  have lk := finite_lookup_integral μ a b K (labels_meas hx hy hm)
  have hp : |XYD μ X Y - (∑ i, ∑ j, K i j*P i j)| ≤ 2/m := by
    have h := integral_error μ hi lk.1 (2/(m:ℝ)) (fun z => by
      have p := gridLabel_bounds hm (hx.mem z)
      have q := gridLabel_bounds hm (hy.mem z)
      exact mix_point hx hy hm (a z) (b z) ⟨(hx.mem z).1,(hx.mem z).2.le⟩
        ⟨(hy.mem z).1,(hy.mem z).2.le⟩ ⟨p.1,p.2.le⟩ ⟨q.1,q.2.le⟩)
    rw [measureReal_univ_eq_one,one_mul,lk.2] at h
    exact h
  have eq : mixB (actualQ μ X Y hm) (m:ℝ)⁻¹ =
      (∑ i, ∑ j, K i j*P i j)-(∑ i, ∑ j, (m:ℝ)⁻¹*(m:ℝ)⁻¹*K i j) := by
    simp only [mixB,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change K i j*(P i j-(m:ℝ)⁻¹*(m:ℝ)⁻¹) = _
    ring
  rw [eq]
  unfold B
  rw [abs_le] at ha hp ⊢
  rw [show (∑ i, ∑ j, K i j * P i j) - (∑ i, ∑ j, (m:ℝ)⁻¹*(m:ℝ)⁻¹*K i j) -
      (XYD μ X Y - A μ X Y) =
      (A μ X Y - ∑ i, ∑ j, (m:ℝ)⁻¹*(m:ℝ)⁻¹*K i j) -
      (XYD μ X Y - ∑ i, ∑ j, K i j * P i j) by ring]
  constructor
  · calc
      -(4/(m:ℝ)) = -(2/(m:ℝ)) - 2/(m:ℝ) := by ring
      _ ≤ _ := sub_le_sub ha.1 hp.2
  · calc
      _ ≤ 2/(m:ℝ) - -(2/(m:ℝ)) := sub_le_sub ha.2 hp.1
      _ = _ := by ring

theorem actual_mixed (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y)
    (n : ℕ) (h : 0<n) : E μ X Y ≤ 4*B μ X Y + 12/(n:ℝ) := by
  have hm : 0<2*n := by omega
  obtain ⟨v,hv,_,hq⟩ := actual_gram hx hy hs hn hm
  have f := finite_mixed v ((↑(2*n):ℝ)⁻¹) (actualQ μ X Y hm) hv hq
  have e := (abs_le.mp (corner_error hx hy hm)).2
  have b := (abs_le.mp (mix_error hx hy hm)).2
  have k : (8:ℝ)/↑(2*n)+4*(4/↑(2*n):ℝ) = 12/(n:ℝ) := by
    push_cast
    ring
  linarith only [f,e,b,k]

#print axioms corner_error
#print axioms mix_error
#print axioms actual_mixed
end
end SignedFour.Bridge
