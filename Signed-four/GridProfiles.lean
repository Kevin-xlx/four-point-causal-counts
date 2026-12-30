import GridCell
import NSDClosure
open MeasureTheory Filter Topology
open scoped BigOperators Interval
namespace SignedFour.Bridge
open PSDWedge FourPointNSDGrid VoyagerCheckerboard
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {m : ℕ}

open ProjectionMoment
lemma grid_integral_error (hm : 0<m) (f : Fin m → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (k : ℝ)
    (h : ∀ i : Fin m, ∀ s ∈ Set.Icc (0:ℝ) 1, |f i s-g (cellCoord m i.val s)| ≤ k) :
    |(∑ i, (m:ℝ)⁻¹*(∫ s in (0:ℝ)..1, f i s))-(∫ x in (0:ℝ)..1,g x)| ≤ k := by
  rw [interval_grid_integral m hm g hg]
  apply avg_error hm
  intro i
  exact unit_interval_error _ _ (hf i) (hg.comp (by unfold cellCoord; fun_prop)) k (h i)

lemma grid_cdf_slice (Q : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) (s : ℝ) :
    Continuous (fun t : ℝ => cdfCell Q i j s t) := by
  have h : Continuous (fun t : ℝ => (s,t)) := continuous_const.prodMk continuous_id
  change Continuous ((fun p : ℝ × ℝ => cdfCell Q i j p.1 p.2) ∘ (fun t : ℝ => (s,t)))
  exact Continuous.comp (g := fun p : ℝ × ℝ => cdfCell Q i j p.1 p.2)
    (f := fun t : ℝ => (s,t)) (cdfCell_continuous Q i j) h

set_option maxHeartbeats 1000000 in
lemma profile_error (hx : Axis μ X) (hy : Axis μ Y) (hm : 0<m)
    (i : Fin m) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |gridMarginalProfile (actualQ μ X Y hm) i s-G μ X Y (cellCoord m i.val s)| ≤ 4/m := by
  have hd : Continuous (D μ X Y).uncurry :=
    (copulaCDF_continuous μ X Y hx.mem hy.mem hx.law hy.law).sub
      (continuous_fst.mul continuous_snd)
  have hc (j : Fin m) : Continuous (fun t : ℝ => cdfCell (actualQ μ X Y hm) i j s t) :=
    grid_cdf_slice (actualQ μ X Y hm) i j s
  exact grid_integral_error hm (fun j t => cdfCell (actualQ μ X Y hm) i j s t)
    (D μ X Y (cellCoord m i.val s))
    hc
    (hd.uncurry_left _) _ (fun j t ht => (actual_cell hx hy hm i j hs ht
      (cellCoord_mem hm i hs) (cellCoord_mem hm j ht)
      (cellCoord_bounds hm i hs) (cellCoord_bounds hm j ht)).2)

lemma tends_error (f : ℕ → ℝ) (x c : ℝ)
    (e : ∀ n : ℕ, 0<n → |f n-x| ≤ c/(n:ℝ)) : Tendsto f atTop (𝓝 x) := by
  have l : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => x-c/(n:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub l
  have hi : Tendsto (fun n : ℕ => x+c/(n:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [(abs_le.mp (e n hn)).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [(abs_le.mp (e n hn)).2]

theorem actual_profiles (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y) :
    vG μ X Y ≤ (-mG μ X Y)*(Real.sqrt (E μ X Y)+mG μ X Y) ∧
    48*vG μ X Y ≤ -mG μ X Y := by
  let Q : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ :=
    fun n => if h : 0<n then actualQ μ X Y h else 0
  have eq (n : ℕ) (h : 0<n) : Q n = actualQ μ X Y h := dif_pos h
  let r := fun n => gridMarginalMean (Q n)
  let t := fun n => ∑ i : Fin n, (n:ℝ)⁻¹ *
    (∫ s in (0:ℝ)..1, (gridMarginalProfile (Q n) i s)^2)
  let e := fun n => cdfCellL2Sq (fun _ : Fin n => (n:ℝ)⁻¹) (Q n)
  have gc := G_cont hx hy
  have lr : Tendsto r atTop (𝓝 (mG μ X Y)) := by
    apply tends_error _ _ 4
    intro n h
    obtain ⟨v,_,_,hq⟩ := actual_gram hx hy hs hn h
    unfold r
    rw [eq n h]
    exact grid_integral_error h _ _ (gridMarginalProfile_continuous _ v hq)
      gc _ (profile_error hx hy h)
  have lt : Tendsto t atTop (𝓝 (sG μ X Y)) := by
    apply tends_error _ _ 24
    intro n h
    obtain ⟨v,_,_,hq⟩ := actual_gram hx hy hs hn h
    unfold t
    rw [eq n h]
    apply grid_integral_error h (fun i s => gridMarginalProfile (actualQ μ X Y h) i s ^ 2)
      (fun x => G μ X Y x ^ 2) (fun i => (gridMarginalProfile_continuous _ v hq i).pow 2)
      (gc.pow 2)
    intro i s hsi
    have ha := profile_error hx hy h i s hsi
    have hb := G_bound hx hy _ (cellCoord_mem h i hsi)
    have hc : (4:ℝ)/n ≤ 4 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
      linarith [show (1:ℝ)≤n by exact_mod_cast h]
    have hp := abs_le.mp ha
    have hg := abs_le.mp hb
    have hd : |gridMarginalProfile (actualQ μ X Y h) i s + G μ X Y (cellCoord n i.val s)| ≤ 6 :=
      abs_le.mpr ⟨by linarith [hp.1,hg.1],by linarith [hp.2,hg.2]⟩
    rw [sq_sub_sq,abs_mul]
    nlinarith only [mul_le_mul ha hd (abs_nonneg _) (by positivity),
      mul_le_mul hd ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6),
      show (4:ℝ)/n*6=24/n by ring]
  have la : Tendsto (fun n => gridMarginalVariance (Q n)) atTop (𝓝 (vG μ X Y)) :=
    lt.sub (lr.pow 2)
  have le : Tendsto e atTop (𝓝 (E μ X Y)) := by
    apply tends_error _ _ 4
    intro n h
    unfold e
    rw [eq n h]
    exact copula_cdf_error h μ X Y hx.mem hy.mem hx.law hy.law
      (gridLabel h ∘ X) (gridLabel h ∘ Y) (fun z => gridLabel_bounds h (hx.mem z))
      (fun z => gridLabel_bounds h (hy.mem z)) (labels_meas hx hy h)
  constructor
  · have ll : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 (Real.sqrt (E μ X Y))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp le
    apply le_of_tendsto_of_tendsto la (lr.neg.mul (ll.add lr))
    filter_upwards [eventually_ge_atTop 1] with n h
    obtain ⟨v,_,_,hq⟩ := actual_gram hx hy hs hn h
    rw [← eq n h] at hq
    have e0 : 0 ≤ e n := by
      unfold e
      rw [negative_cdfCellL2Sq_gram _ (Q n) v hq]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have b := nsd_grid_marginal_gram_variance (Q n) v hq
      (Real.sqrt (e n)) (-r n) (Real.sqrt_nonneg _) rfl (Real.sq_sqrt e0)
    rw [sub_neg_eq_add] at b
    exact b
  · apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (48:ℝ))).mul la) lr.neg
    filter_upwards [eventually_ge_atTop 1] with n h
    obtain ⟨v,hv,hb,hq⟩ := actual_gram hx hy hs hn h
    rw [← eq n h] at hq
    exact nsd_grid_marginal_variance h (Q n) v hv hb hq

#print axioms actual_profiles
end
end SignedFour.Bridge
