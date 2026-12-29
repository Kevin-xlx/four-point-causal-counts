import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace FourPointCertificate
noncomputable section

/-- Pure scalar certificate for the normalized NSD contradiction.
No assumption on an actual probabilistic model is encoded here. -/
theorem normalized_nsd_contradiction
    (h t b y r : ℝ)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hy : 0 ≤ y) (hyh : y ≤ 18*h)
    (hymax : y ≤ 3/2) (hb1 : b ≤ t-t^2) (hb2 : 48*b*h ≤ t)
    (hr : r ≤ 21/8)
    (hrlow : 7-21*b+20*t^2-10*t*y+13*y^2/16 ≤ r) : False := by
  by_cases hsmall : y ≤ 2/3
  · have hratio : 0 ≤ 105/41-(133/656 : ℝ)*(y+2/3) := by linarith
    have hf : 994/369 ≤ 7-(21+10*y)^2/164+13*y^2/16 := by
      have hp := mul_nonneg (sub_nonneg.mpr hsmall) hratio
      nlinarith
    have hsquare : 0 ≤ (82*t-21-10*y)^2/164 := div_nonneg (sq_nonneg _) (by norm_num)
    have hlower : 7-(21+10*y)^2/164+13*y^2/16 ≤ r := by
      nlinarith
    linarith
  · have hymin : (2/3 : ℝ) ≤ y := le_of_not_ge hsmall
    have hby : 8*y*b ≤ 3*t := by
      have hp := mul_le_mul_of_nonneg_right hyh hb
      nlinarith
    have hy2 : 0 < y^2 := sq_pos_of_pos (by linarith)
    have hzmin : (4/9 : ℝ) ≤ y^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hymin) (show 0 ≤ y+2/3 by linarith)]
    have hzmax : y^2 ≤ (9/4 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hymax) (show 0 ≤ y+3/2 by linarith)]
    let f : ℝ → ℝ := fun z => 65/32*z-7/16*z^2-3969/5120
    have hf1 : 0 < f (4/9) := by norm_num [f]
    have hf2 : 0 < f (9/4) := by norm_num [f]
    have hf : 0 < f (y^2) := by
      have hsec : 0 ≤ (7/16 : ℝ)*(y^2-4/9)*(9/4-y^2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hzmin)) (sub_nonneg.mpr hzmax)
      have hlinear : 0 < f (4/9)+(f (9/4)-f (4/9))/(9/4-4/9)*(y^2-4/9) := by
        have hslope : 0 < (f (9/4)-f (4/9))/(9/4-4/9) := by norm_num [f]
        exact add_pos_of_pos_of_nonneg hf1 (mul_nonneg hslope.le (sub_nonneg.mpr hzmin))
      have hidentity : f (y^2) =
          f (4/9)+(f (9/4)-f (4/9))/(9/4-4/9)*(y^2-4/9)+
            (7/16)*(y^2-4/9)*(9/4-y^2) := by
        unfold f
        ring
      rw [hidentity]
      exact add_pos_of_pos_of_nonneg hlinear hsec
    have hmr := mul_le_mul_of_nonneg_right hrlow hy2.le
    have hmb := mul_le_mul_of_nonneg_right hby (show 0 ≤ (21/8 : ℝ)*y by positivity)
    have hrs := mul_le_mul_of_nonneg_right hr hy2.le
    have hsquare : 0 ≤ (40*y*t-10*y^2-63/8)^2/80 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    have hidentity :
        (7-21*b+20*t^2-10*t*y+13*y^2/16)*y^2 -
          3*y^2 =
        (40*y*t-10*y^2-63/8)^2/80 + f (y^2) +
          (21/8)*y*(3*t-8*y*b) := by
      unfold f
      ring
    have hpos : 0 ≤ (21/8 : ℝ)*y*(3*t-8*y*b) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hby)
    have hstrict : 0 < (7-21*b+20*t^2-10*t*y+13*y^2/16)*y^2-3*y^2 := by
      rw [hidentity]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hsquare hf) hpos
    linarith only [hmr,hrs,hstrict,hy2]

/-- The NSD scalar bound: 9 h² is bounded by total variation δ under the
specified scalar inequalities. The structural probability/Gram reduction
providing the premises is not asserted by this theorem. -/
theorem nsd_scalar_stability
    (h q a δ τ R : ℝ)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1/12)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (ha1 : a ≤ q*(h-q)) (ha2 : 48*a ≤ q)
    (hτ : |τ| ≤ 2*δ) (hR : 24*R ≤ 7*δ)
    (hbound : 7*h^2-21*a+20*q^2+10*q*τ+13*τ^2/16 ≤ R) :
    9*h^2 ≤ δ := by
  by_contra! hbad
  have hh : 0 < h := by
    by_contra! hn
    have hz : h=0 := le_antisymm hn hh0
    simp [hz] at hbad
    linarith
  have hh2 : 0 < h^2 := sq_pos_of_pos hh
  let t := q/h
  let b := a/h^2
  let s := τ/h
  let y := max 0 (-s)
  let r := R/h^2
  have ht : 0 ≤ t := div_nonneg hq hh.le
  have hb : 0 ≤ b := div_nonneg ha hh2.le
  have hy : 0 ≤ y := le_max_left _ _
  have hs : -s ≤ 18*h := by
    change -(τ/h) ≤ _
    rw [← neg_div, div_le_iff₀ hh]
    have hn := (abs_le.mp hτ).1
    nlinarith
  have hyh : y ≤ 18*h := max_le (by positivity) hs
  have hymax : y ≤ 3/2 := by linarith
  have hb1 : b ≤ t-t^2 := by
    have he : t-t^2=q*(h-q)/h^2 := by
      dsimp [t]
      field_simp
      <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right ha1 hh2.le
  have hb2 : 48*b*h ≤ t := by
    have he : 48*b*h = (48*a)/h := by
      dsimp [b]
      field_simp
      <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right ha2 hh.le
  have hr : r ≤ 21/8 := by
    exact (div_le_iff₀ hh2).mpr (by linarith)
  have hrlow0 : 7-21*b+20*t^2+10*t*s+13*s^2/16 ≤ r := by
    have he : 7-21*b+20*t^2+10*t*s+13*s^2/16 =
        (7*h^2-21*a+20*q^2+10*q*τ+13*τ^2/16)/h^2 := by
      dsimp [b,t,s]
      field_simp
      <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right hbound hh2.le
  have hrlow : 7-21*b+20*t^2-10*t*y+13*y^2/16 ≤ r := by
    by_cases hneg : s ≤ 0
    · have hy' : y = -s := max_eq_right (neg_nonneg.mpr hneg)
      rw [hy']
      linarith
    · have hspos : 0 ≤ s := le_of_lt (lt_of_not_ge hneg)
      have hy' : y = 0 := max_eq_left (neg_nonpos.mpr hspos)
      rw [hy']
      nlinarith [mul_nonneg ht hspos, sq_nonneg s]
  exact normalized_nsd_contradiction h t b y r ht hb hy hyh hymax hb1 hb2 hr hrlow

/-- Scalar consequence of the four-point variance and score relationships
and a three-point sharp-18 inequality: 16 E ≤ δ. These premises are intentionally
explicit; the actual four-point probability identities are separate. -/
theorem psd_scalar_stability (E δ ε Δ τ : ℝ)
    (hε : 9*E ≤ ε)
    (hidentity : ε = Δ/16 - 3*τ^2/32)
    (hscore : Δ ≤ 9*δ) :
    16*E ≤ δ := by
  nlinarith [sq_nonneg τ]


/-- Uniform permutation inversion law on four labels. -/
def flatFour : Fin 7 → ℝ := ![1/24,3/24,5/24,6/24,5/24,3/24,1/24]

def centeredScore (k : Fin 7) : ℝ := ((k.val:ℝ)-3)^2

def fourTV (p : Fin 7 → ℝ) : ℝ := (∑ k, |p k-flatFour k|)/2

def fourVarianceExcess (p : Fin 7 → ℝ) : ℝ :=
    (∑ k, centeredScore k*p k)-13/6

lemma flatFour_sum : ∑ k, flatFour k = 1 := by
  norm_num [Fin.sum_univ_succ,flatFour]

lemma flatFour_score : ∑ k, centeredScore k*flatFour k=13/6 := by
  norm_num [Fin.sum_univ_succ,flatFour,centeredScore]

lemma centeredScore_bound (k : Fin 7) : |centeredScore k-9/2| ≤ 9/2 := by
  fin_cases k <;> norm_num [centeredScore,abs_of_nonneg]

/-- The exact four-point squared-count score is 9-Lipschitz in total variation. -/
theorem four_variance_score_bound (p : Fin 7 → ℝ) (hp : ∑ k,p k=1) :
    |fourVarianceExcess p| ≤ 9*fourTV p := by
  have hsum : ∑ k, (p k-flatFour k)=0 := by
    rw [Finset.sum_sub_distrib,hp,flatFour_sum,sub_self]
  have he : fourVarianceExcess p=∑ k,(centeredScore k-9/2)*(p k-flatFour k) := by
    unfold fourVarianceExcess
    calc
      _ = ∑ k,centeredScore k*(p k-flatFour k) := by
        simp only [mul_sub,Finset.sum_sub_distrib,flatFour_score]
      _ = (∑ k,centeredScore k*(p k-flatFour k))-(9/2:ℝ)*(∑ k,(p k-flatFour k)) := by
        rw [hsum,mul_zero,sub_zero]
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
  rw [he]
  calc
    _ ≤ ∑ k, |(centeredScore k-9/2)*(p k-flatFour k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k,(9/2:ℝ)*|p k-flatFour k| := by
      apply Finset.sum_le_sum; intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (centeredScore_bound k) (abs_nonneg _)
    _ = 9*fourTV p := by unfold fourTV; rw [← Finset.mul_sum]; ring

/-- The PSD stability implication with actual seven-bin probability mass data,
rather than an assumed score bound. The variance-to-three-point identity is an
explicit premise pending independent joint-law verification. -/
theorem psd_count_stability (p : Fin 7 → ℝ) (hp : ∑ k,p k=1)
    (E ε τ : ℝ) (hε : 9*E ≤ ε)
    (hidentity : ε = fourVarianceExcess p/16-3*τ^2/32) :
    16*E ≤ fourTV p :=
  psd_scalar_stability E (fourTV p) ε (fourVarianceExcess p) τ hε hidentity
    ((le_abs_self _).trans (four_variance_score_bound p hp))

#print axioms four_variance_score_bound
#print axioms psd_count_stability

#print axioms normalized_nsd_contradiction
#print axioms nsd_scalar_stability
#print axioms psd_scalar_stability
end
end FourPointCertificate

