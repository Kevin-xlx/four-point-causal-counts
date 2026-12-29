import FourPointMoments
import InversionCount

open MeasureTheory Filter
open scoped BigOperators Interval
namespace FourPointProduct
open PSDWedge VoyagerCheckerboard VoyagerRankWedge VoyagerIID
noncomputable section
attribute [local instance] Classical.propDecidable

def Discordant {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) : Prop :=
  (X z.1 < X z.2 ∧ Y z.2 < Y z.1) ∨ (X z.2 < X z.1 ∧ Y z.1 < Y z.2)

def dNat {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) : ℕ :=
  if Discordant X Y z then 1 else 0

def discord {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) : ℝ :=
  (dNat X Y z:ℝ)

lemma discordant_measurable {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω→ℝ)
    (hX : Measurable X) (hY : Measurable Y) : MeasurableSet {z | Discordant X Y z} := by
  unfold Discordant
  exact ((measurableSet_lt (hX.comp measurable_fst) (hX.comp measurable_snd)).inter
    (measurableSet_lt (hY.comp measurable_snd) (hY.comp measurable_fst))).union
    ((measurableSet_lt (hX.comp measurable_snd) (hX.comp measurable_fst)).inter
    (measurableSet_lt (hY.comp measurable_fst) (hY.comp measurable_snd)))

lemma dNat_measurable {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω→ℝ)
    (hX : Measurable X) (hY : Measurable Y) : Measurable (dNat X Y) :=
  Measurable.ite (discordant_measurable X Y hX hY) measurable_const measurable_const

lemma discord_measurable {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω→ℝ)
    (hX : Measurable X) (hY : Measurable Y) : Measurable (discord X Y) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (dNat_measurable X Y hX hY)

lemma dNat_bound {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) : dNat X Y z≤1 := by
  unfold dNat; split <;> omega

lemma discord_bound {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) : |discord X Y z|≤1 := by
  unfold discord dNat; split <;> norm_num

lemma discord_sym {Ω : Type*} (X Y : Ω→ℝ) (x y : Ω) : discord X Y (x,y)=discord X Y (y,x) := by
  unfold discord dNat Discordant
  simp [or_comm]

lemma discord_idem {Ω : Type*} (X Y : Ω→ℝ) (z : Ω×Ω) :
    discord X Y z*discord X Y z=discord X Y z := by
  unfold discord dNat; split <;> norm_num

def countNat {Ω : Type*} {N M : ℕ} (X Y : Ω→ℝ) (es : Fin M→Fin N×Fin N)
    (ω : Fin N→Ω) : ℕ :=
  ∑ k, dNat X Y (ω (es k).1,ω (es k).2)

lemma countNat_le {Ω : Type*} {N M : ℕ} (X Y : Ω→ℝ) (es : Fin M→Fin N×Fin N)
    (ω : Fin N→Ω) : countNat X Y es ω≤M := by
  unfold countNat
  calc
    _ ≤ ∑ k : Fin M, 1 := Finset.sum_le_sum (fun k _ => dNat_bound X Y _)
    _ = _ := by simp

def countFin {Ω : Type*} {N M : ℕ} (X Y : Ω→ℝ) (es : Fin M→Fin N×Fin N)
    (ω : Fin N→Ω) : Fin (M+1) :=
  ⟨countNat X Y es ω,Nat.lt_succ_of_le (countNat_le X Y es ω)⟩

lemma countNat_measurable {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) (es : Fin M→Fin N×Fin N) :
    Measurable (countNat X Y es) := by
  unfold countNat
  apply Finset.measurable_sum
  intro k _
  exact (dNat_measurable X Y hX hY).comp ((measurable_pi_apply (es k).1).prodMk (measurable_pi_apply (es k).2))

lemma countFin_measurable {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) (es : Fin M→Fin N×Fin N) :
    Measurable (countFin X Y es) := by
  let f : ℕ→Fin (M+1) := fun n => ⟨min n M,by omega⟩
  have he : countFin X Y es = f ∘ countNat X Y es := by
    funext ω
    apply Fin.ext
    exact (min_eq_left (countNat_le X Y es ω)).symm
  rw [he]
  exact (measurable_of_countable f).comp (countNat_measurable X Y hX hY es)

lemma sumEdges_eq_count {Ω : Type*} {N M : ℕ} (X Y : Ω→ℝ) (es : Fin M→Fin N×Fin N)
    (ω : Fin N→Ω) :
    sumEdges (discord X Y) es ω = ((countFin X Y es ω).val:ℝ) := by
  simp [sumEdges,edgeBy,edge,discord,countFin,countNat,Nat.cast_sum]

def countLaw {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (μ : Measure Ω)
    (X Y : Ω→ℝ) (es : Fin M→Fin N×Fin N) (k : Fin (M+1)) : ℝ :=
  (iid μ N).real {ω | countFin X Y es ω=k}

lemma countLaw_sum {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y)
    (es : Fin M→Fin N×Fin N) :
    ∑ k,countLaw μ X Y es k=1 := by
  unfold countLaw
  have h := sum_measureReal_preimage_singleton (μ:=iid μ N) Finset.univ
    (f:=countFin X Y es) (fun k _ => countFin_measurable X Y hX hY es (measurableSet_singleton k))
  simpa [Set.preimage,Finset.coe_univ,measureReal_def] using h

lemma count_integral {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y)
    (es : Fin M→Fin N×Fin N) (f : Fin (M+1)→ℝ) :
    (∫ ω,f (countFin X Y es ω) ∂iid μ N) = ∑ k,f k*countLaw μ X Y es k := by
  have hm := countFin_measurable X Y hX hY es
  have hfm : Measurable f := measurable_of_countable f
  rw [← integral_map (μ:=iid μ N) hm.aemeasurable hfm.aestronglyMeasurable]
  have hf : Integrable f ((iid μ N).map (countFin X Y es)) :=
    (integrable_const (∑ k,|f k|)).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_univ k))
  rw [integral_fintype f hf]
  apply Finset.sum_congr rfl; intro k _
  rw [smul_eq_mul, mul_comm]
  unfold countLaw
  simp only [measureReal_def]
  rw [Measure.map_apply hm (measurableSet_singleton k)]
  rfl

def fourLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) : Fin 7→ℝ :=
  countLaw μ X Y edges4

def fourTVActual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) : ℝ :=
  FourPointCertificate.fourTV (fourLaw μ X Y)

def threeEndProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) : ℝ :=
  (iid μ 3).real {ω | countFin X Y edges3 ω=0 ∨ countFin X Y edges3 ω=3}

lemma three_centered_endpoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) :
    (∫ ω,(sumEdges (discord X Y) edges3 ω-3/2)^2 ∂iid μ 3)=1/4+2*threeEndProb μ X Y := by
  let E : Set (Fin 3→Ω) := {ω | countFin X Y edges3 ω=0 ∨ countFin X Y edges3 ω=3}
  have hE : MeasurableSet E := ((countFin_measurable X Y hX hY edges3) (measurableSet_singleton 0)).union
      ((countFin_measurable X Y hX hY edges3) (measurableSet_singleton 3))
  have he (ω : Fin 3→Ω) : (sumEdges (discord X Y) edges3 ω-3/2)^2 =
      1/4+E.indicator (fun _ => (2:ℝ)) ω := by
    rw [sumEdges_eq_count]
    unfold E
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
    have hc (k : Fin 4) : ((k.val:ℝ)-3/2)^2 = 1/4 + (if k=0 ∨ k=3 then 2 else 0) := by
      fin_cases k <;> norm_num <;> first | decide | (simp (disch := decide) only [if_pos, if_neg]; norm_num)
    exact hc (countFin X Y edges3 ω)
  simp_rw [he]
  rw [integral_add,integral_const,integral_indicator hE,integral_const]
  · simp [threeEndProb,E,measureReal_def,Measure.restrict_apply MeasurableSet.univ,mul_comm]
  · exact integrable_const _
  · exact (integrable_const _).indicator hE

lemma four_centered_score {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) :
    (∫ ω,(sumEdges (discord X Y) edges4 ω-3)^2 ∂iid μ 4)-13/6 =
      FourPointCertificate.fourVarianceExcess (fourLaw μ X Y) := by
  simp_rw [sumEdges_eq_count]
  rw [show (∫ ω,((↑(countFin X Y edges4 ω).val:ℝ)-3)^2 ∂iid μ 4) =
      ∑ k, FourPointCertificate.centeredScore k*countLaw μ X Y edges4 k from
        count_integral μ X Y hX hY edges4 FourPointCertificate.centeredScore]
  rfl

/-- Exact conversion of the actual four-point score excess to the previously
defined three-point endpoint excess, with no probabilistic assumptions hidden. -/
theorem actual_four_three_excess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) :
    threeEndProb μ X Y/2-1/6 =
      FourPointCertificate.fourVarianceExcess (fourLaw μ X Y)/16-
        3*(1-meanEdge μ (discord X Y)*2)^2/32 := by
  have h := actual_iid_moment_identity μ (discord X Y) (discord_measurable X Y hX hY)
    (discord_bound X Y) (discord_sym X Y) (discord_idem X Y)
  rw [three_centered_endpoint μ X Y hX hY, four_centered_score μ X Y hX hY] at h
  linarith

#print axioms actual_four_three_excess
end
end FourPointProduct

