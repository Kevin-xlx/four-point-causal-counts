import ActualSquare
import IntegratedQuadrant
import NSDGridLimit

/- Private draft. The three approximation estimates in GridTargets are OPEN.
   No claim of an unconditional NSD stability theorem. -/
open MeasureTheory Filter Topology
open scoped Interval
namespace SignedFour.Bridge
open SignMoment ProjectionMoment FourPointProduct FourPointCertificate FourPointTVBounds
open PSDWedge FourPointNSDGrid FourPointNSDStructural
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ}

theorem actual_remaining (hx : Axis μ X) (hy : Axis μ Y) : Remaining μ X Y :=
  ⟨three_actual hx hy, integrate_actual hx hy, expandZ_actual hx hy, squared_actual hx hy,
    gap_eq_cuts μ X Y hx hy, signed_identity μ X Y hx hy, projection_identity μ X Y hx hy⟩

def mG (μ : Measure Ω) (X Y : Ω → ℝ) := ∫ t in (0:ℝ)..1, G μ X Y t
def sG (μ : Measure Ω) (X Y : Ω → ℝ) := ∫ t in (0:ℝ)..1, G μ X Y t ^ 2
def vG (μ : Measure Ω) (X Y : Ω → ℝ) := sG μ X Y - (mG μ X Y)^2

lemma mean_profile (hx : Axis μ X) (hy : Axis μ Y) :
    mG μ X Y = ∫ z, ctr (X z)*ctr (Y z) ∂μ := by
  have he := layer_exchange (ν := μ) (f := X) (w := fun z => ctr (Y z))
    hx.meas (ctrM hy) (fun z => ⟨(hx.mem z).1,(hx.mem z).2.le⟩) (ctr_le hy)
  have e : (G μ X Y) =ᵐ[TwoCut.line]
      (fun a => -(∫ z, layer X (fun z => ctr (Y z)) (z,a) ∂μ)) := by
    filter_upwards [line_mem] with a ha
    exact G_layer hx hy a ha
  unfold mG
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ a, G μ X Y a ∂TwoCut.line) = _
  rw [integral_congr_ae e,integral_neg,he]
  have p (z : Ω) : ctr (Y z)*(1-X z) = (1/2)*ctr (Y z)-ctr (X z)*ctr (Y z) := by
    unfold ctr
    ring
  simp_rw [p]
  rw [integral_sub ((small (ctrM hy) (ctr_le hy)).const_mul _)
      (small ((ctrM hx).mul (ctrM hy)) (fun z => prod_le (ctr_le hx z) (ctr_le hy z))),
    integral_const_mul,ctr_avg hy]
  ring

lemma symmetric_profile (hs : CopulaSymmetric μ X Y) : H μ X Y = G μ X Y := by
  funext y
  unfold H G
  apply intervalIntegral.integral_congr
  intro x _
  have he : VoyagerCheckerboard.strictCDF μ X Y x y =
      VoyagerCheckerboard.strictCDF μ X Y y x :=
    hs (Set.Iio x) (Set.Iio y) measurableSet_Iio measurableSet_Iio
  unfold D
  dsimp only
  rw [he,mul_comm x y]

lemma nsd_test (hn : CopulaNegativeCovariance μ X Y) (hx : Axis μ X) (hy : Axis μ Y)
    (f : ℝ → ℝ) (mf : Measurable f) (b : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ 1) :
    (∫ z, f (X z)*f (Y z) ∂μ) ≤ (∫ z, f (X z) ∂μ)^2 := by
  let S := Set.Icc (0:ℝ) 1
  have hb (t : ℝ) : |S.indicator f t| ≤ 1 := by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]; exact b _ ht
    · simp [ht]
  have h := hn (S.indicator f) (mf.indicator measurableSet_Icc) ⟨1,hb⟩
  have x (z : Ω) : S.indicator f (X z) = f (X z) :=
    Set.indicator_of_mem (show X z ∈ S from ⟨(hx.mem z).1,(hx.mem z).2.le⟩) _
  have y (z : Ω) : S.indicator f (Y z) = f (Y z) :=
    Set.indicator_of_mem (show Y z ∈ S from ⟨(hy.mem z).1,(hy.mem z).2.le⟩) _
  simpa only [x,y] using h

lemma profile_center (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y) :
    8*W μ X Y-12*DT μ X Y ≥ 8*(tau μ X Y/4-mG μ X Y)^2 -
      24*mG μ X Y*(tau μ X Y/4-mG μ X Y) - 9*vG μ X Y := by
  let g := G μ X Y
  let x := fun z => g (X z)
  let y := fun z => g (Y z)
  let d := dev μ X Y
  have mg : Measurable g := (G_cont hx hy).measurable
  have mx : Measurable x := mg.comp hx.meas
  have my : Measurable y := mg.comp hy.meas
  have bx (z : Ω) : |x z| ≤ 1 := G_bound hx hy _ ⟨(hx.mem z).1,(hx.mem z).2.le⟩
  have byy (z : Ω) : |y z| ≤ 1 := G_bound hx hy _ ⟨(hy.mem z).1,(hy.mem z).2.le⟩
  have md : Measurable d := devM hx hy
  have bd : ∀ z, |d z| ≤ 1 := dev_le hx hy
  have idd : Integrable d μ := small md bd
  have ht : T μ X Y = fun z => x z + y z := by
    unfold T
    rw [symmetric_profile hs] <;> rfl
  have ix : Integrable x μ := small mx bx
  have iy : Integrable y μ := small my byy
  have xx : Integrable (fun z => x z^2) μ := by
    simp_rw [pow_two]
    exact small (mx.mul mx) (fun z => prod_le (bx z) (bx z))
  have yy : Integrable (fun z => y z^2) μ := by
    simp_rw [pow_two]
    exact small (my.mul my) (fun z => prod_le (byy z) (byy z))
  have xy : Integrable (fun z => x z*y z) μ :=
    small (mx.mul my) (fun z => prod_le (bx z) (byy z))
  have e2 (z : Ω) : T μ X Y z ^ 2 = x z^2+y z^2+2*(x z*y z) := by rw [ht]; ring
  have ex : (∫ z, x z ∂μ) = mG μ X Y := axis_integral hx g mg
  have ey : (∫ z, y z ∂μ) = mG μ X Y := axis_integral hy g mg
  have ex2 : (∫ z, x z^2 ∂μ) = sG μ X Y := axis_integral hx (fun t => g t^2) (mg.pow_const 2)
  have ey2 : (∫ z, y z^2 ∂μ) = sG μ X Y := axis_integral hy (fun t => g t^2) (mg.pow_const 2)
  have ec : (∫ z, x z*y z ∂μ) ≤ (∫ z, x z ∂μ)^2 := nsd_test hn hx hy g mg (G_bound hx hy)
  rw [ex] at ec
  apply centered_quadratic_bound μ d (T μ X Y) (tau μ X Y/4-mG μ X Y) (mG μ X Y)
    (vG μ X Y) idd
  · rw [ht]; exact ix.add iy
  · simp_rw [pow_two]; exact small (md.mul md) (fun z => prod_le (bd z) (bd z))
  · simp_rw [e2]; exact (xx.add yy).add (xy.const_mul _)
  · rw [ht]
    simp_rw [mul_add]
    exact (small (md.mul mx) (fun z => prod_le (bd z) (bx z))).add
      (small (md.mul my) (fun z => prod_le (bd z) (byy z)))
  · have hz := mean_Z hx hy
    unfold centerZ at hz
    rw [integral_add (small ((ctrM hx).mul (ctrM hy))
      (fun z => prod_le (ctr_le hx z) (ctr_le hy z))) idd,← mean_profile hx hy] at hz
    unfold d
    linarith only [hz]
  · rw [ht,integral_add ix iy,ex,ey]; ring
  · simp_rw [e2]
    have ea := integral_add (xx.add yy) (xy.const_mul (2:ℝ))
    simp only [Pi.add_apply] at ea
    rw [ea,integral_add xx yy,integral_const_mul,ex2,ey2]
    unfold vG
    linarith only [ec]

/-- These are the remaining quantitative goals. No approximation of the rank
    law is needed here. The B estimate has an explicit finite error budget. -/
structure GridTargets (μ : Measure Ω) (X Y : Ω → ℝ) : Prop where
  gram : vG μ X Y ≤ (-mG μ X Y)*(Real.sqrt (E μ X Y)+mG μ X Y)
  periodic : 48*vG μ X Y ≤ -mG μ X Y
  mixed : ∀ n : ℕ, 0 < n → E μ X Y ≤ 4*B μ X Y + 12/(n:ℝ)

lemma mixed_limit (b : GridTargets μ X Y) : E μ X Y / 4 ≤ B μ X Y := by
  have l : Tendsto (fun n : ℕ => 4*B μ X Y + 12/(n:ℝ)) atTop (𝓝 (4*B μ X Y+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have e : ∀ᶠ n : ℕ in atTop, E μ X Y ≤ 4*B μ X Y + 12/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n h
    exact b.mixed n h
  have h := le_of_tendsto_of_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => E μ X Y) atTop (𝓝 (E μ X Y))) l e
  linarith

lemma variance_nonneg (hx : Axis μ X) (hy : Axis μ Y) : 0 ≤ vG μ X Y := by
  let f := fun z => G μ X Y (X z)
  have mg := (G_cont hx hy).measurable
  have mf : Measurable f := mg.comp hx.meas
  have b (z : Ω) : |f z| ≤ 1 := G_bound hx hy _ ⟨(hx.mem z).1,(hx.mem z).2.le⟩
  have i : Integrable f μ := small mf b
  have j : Integrable (fun z => f z^2) μ := by
    simp_rw [pow_two]; exact small (mf.mul mf) (fun z => prod_le (b z) (b z))
  let m := mG μ X Y
  have ex : (∫ z, f z ∂μ) = m := axis_integral hx _ mg
  have ex2 : (∫ z, f z^2 ∂μ) = sG μ X Y :=
    axis_integral hx (fun t => G μ X Y t^2) (mg.pow_const 2)
  have h : 0 ≤ ∫ z, f z^2 - (2*m)*f z + m^2 ∂μ :=
    integral_nonneg (fun z => by
      change 0 ≤ f z^2 - (2*m)*f z + m^2
      nlinarith [sq_nonneg (f z-m)])
  have ea := integral_add (j.sub (i.const_mul (2*m))) (integrable_const (m^2) (μ := μ))
  simp only [Pi.sub_apply] at ea
  rw [ea,integral_sub j (i.const_mul _),integral_const_mul,integral_const,measureReal_univ_eq_one,
    one_smul,ex,ex2] at h
  change 0 ≤ sG μ X Y - m^2
  linarith

theorem nsd_conditional (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y)
    (b : GridTargets μ X Y) : 9*E μ X Y ≤ fourTVActual μ X Y := by
  let h := Real.sqrt (E μ X Y)
  have e0 : 0 ≤ E μ X Y := by
    unfold E
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    apply intervalIntegral.integral_nonneg zero_le_one
    intro y _
    exact sq_nonneg _
  have he : h^2 = E μ X Y := Real.sq_sqrt e0
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have up : E μ X Y ≤ 1/144 := actual_nsd_cdf_upper μ X Y hx.meas hy.meas
    hx.mem hy.mem hx.law hy.law hs hn
  have h1 : h ≤ 1/12 := by nlinarith
  have va := variance_nonneg hx hy
  have per := b.periodic
  have q0 : 0 ≤ -mG μ X Y := by linarith
  have hp : ∑ k, fourLaw μ X Y k = 1 := countLaw_sum μ X Y hx.meas hy.meas edges4
  have tauB := tau_tv_bound _ hp
  have rB := R_tv_bound _ hp
  have d0 : 0 ≤ fourTVActual μ X Y := by
    unfold fourTVActual fourTV
    positivity
  have hl : L μ X Y = 2*(vG μ X Y+(-mG μ X Y)^2) := by
    unfold L vG sG
    rw [symmetric_profile hs]
    ring
  have r := R_lower_from_structural_identity h (-mG μ X Y) (vG μ X Y) (tau μ X Y)
    (score μ X Y) (B μ X Y) (W μ X Y) (L μ X Y) (DT μ X Y)
    (mG μ X Y) (tau μ X Y/4-mG μ X Y) (by ring) rfl hl
    (by rw [he]; exact mixed_limit b) (profile_center hx hy hs hn)
    (by rw [he]; exact mixed_R_of_remaining μ X Y hx hy (actual_remaining hx hy))
  rw [← he]
  exact nsd_scalar_stability h (-mG μ X Y) (vG μ X Y) (fourTVActual μ X Y)
    (tau μ X Y) (score μ X Y) h0 h1 q0 va d0
    (by rw [sub_neg_eq_add]; exact b.gram) per tauB rB r

#print axioms actual_remaining
#print axioms profile_center
#print axioms nsd_conditional
end
end SignedFour.Bridge
