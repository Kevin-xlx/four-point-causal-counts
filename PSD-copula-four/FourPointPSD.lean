import FourPointCount

open MeasureTheory Filter
open scoped BigOperators Interval
namespace FourPointProduct
open PSDWedge VoyagerCheckerboard VoyagerRankWedge VoyagerIID
noncomputable section
attribute [local instance] Classical.propDecidable

lemma dNat_tiefree {Ω : Type*} (X Y : Ω→ℝ) (u v : Ω)
    (hx : X u≠X v) (hy : Y u≠Y v) :
    dNat X Y (u,v) = if (X u < X v ↔ Y u < Y v) then 0 else 1 := by
  unfold dNat Discordant
  simp only [Prod.fst,Prod.snd]
  rcases lt_or_gt_of_ne hx with h1|h1 <;> rcases lt_or_gt_of_ne hy with h2|h2
  all_goals simp [h1,h2,not_lt_of_gt h1,not_lt_of_gt h2]

lemma count3_eq_inversions {Ω : Type*} (X Y : Ω→ℝ) (ω : Fin 3→Ω)
    (hx : Function.Injective (fun i => X (ω i))) (hy : Function.Injective (fun i => Y (ω i))) :
    countNat X Y edges3 ω = inversionCount3 (fun i => X (ω i)) (fun i => Y (ω i)) := by
  have he (i j : Fin 3) (hij : i≠j) :
      dNat X Y (ω i,ω j) = if Agree (fun i => X (ω i)) (fun i => Y (ω i)) i j then 0 else 1 :=
    by
      rw [dNat_tiefree X Y (ω i) (ω j) (fun e => hij (hx e)) (fun e => hij (hy e))]
      unfold Agree
      split <;> simp_all
  unfold countNat inversionCount3
  simp [Fin.sum_univ_succ,edges3,he 0 1 (by decide),he 0 2 (by decide),he 1 2 (by decide),add_assoc]

@[simp] lemma sampleValues_nest3 {Ω : Type*} [MeasurableSpace Ω] (X : Ω→ℝ) (ω : Fin 3→Ω) :
    sampleValues X (nest3 Ω ω) = fun i => X (ω i) := by
  funext i
  fin_cases i <;> rfl

lemma pi3_injective_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω→ℝ)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a) :
    ∀ᵐ ω ∂iid μ 3, Function.Injective (fun i => X (ω i)) := by
  have h := (nest3_preserving μ).quasiMeasurePreserving.tendsto_ae.eventually (iid_injective_ae μ X hx hX)
  filter_upwards [h] with ω hw
  change Function.Injective (sampleValues X (nest3 Ω ω)) at hw
  rw [sampleValues_nest3] at hw
  exact hw

lemma pi4_injective_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω→ℝ)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a) :
    ∀ᵐ ω ∂iid μ 4, Function.Injective (fun i => X (ω i)) := by
  have h := (dropLast_preserving μ 3).quasiMeasurePreserving.tendsto_ae.eventually (pi3_injective_ae μ X hx hX)
  have h01 : ∀ᵐ ω ∂iid μ 4,X (ω 0)≠X (ω 1) := by
    filter_upwards [h] with ω hw
    exact fun he => (by decide : (0:Fin 3)≠1) (hw he)
  have hall (i j : Fin 4) : ∀ᵐ ω ∂iid μ 4, i≠j → X (ω i)≠X (ω j) := by
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (by simp [hij])
    · obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 4,i≠k ∧ j≠k := by
        fin_cases i <;> fin_cases j <;> first | contradiction | decide
      obtain ⟨σ,hi,hj,hk⟩ := perm4_triple i j k hij hik hjk
      have hperm (ω : Fin 4→Ω) : (MeasurableEquiv.piCongrLeft (fun _ => Ω) σ.symm) ω = ω ∘ σ := by
        funext l
        have hh := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β:=fun _ => Ω) ω (σ l)
        simpa using hh
      have h' := (iid_perm_preserving μ σ.symm).quasiMeasurePreserving.tendsto_ae.eventually h01
      filter_upwards [h'] with ω hw _
      simpa [hperm,Function.comp_def,hi,hj] using hw
  have hall' : ∀ᵐ ω ∂iid μ 4, ∀ i j : Fin 4, i≠j → X (ω i)≠X (ω j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hall i
  filter_upwards [hall'] with ω hw
  intro i j he
  by_cases hij : i=j
  · exact hij
  · exact False.elim (hw i j hij he)

lemma threeEndProb_eq_actual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b}=b-a) :
    threeEndProb μ X Y =
      (iid3 μ).real {ω | inversionCount3 (sampleValues X ω) (sampleValues Y ω)=0 ∨
        inversionCount3 (sampleValues X ω) (sampleValues Y ω)=3} := by
  change threeEndProb μ X Y = (μ.prod (μ.prod μ)).real _
  rw [← (nest3_preserving μ).map_eq]
  simp only [threeEndProb,measureReal_def,MeasurableEquiv.map_apply]
  congr 1
  apply measure_congr
  filter_upwards [pi3_injective_ae μ X hx hX,pi3_injective_ae μ Y hy hY] with ω hxω hyω
  change (countFin X Y edges3 ω=0 ∨ countFin X Y edges3 ω=3) =
    (inversionCount3 (sampleValues X (nest3 Ω ω)) (sampleValues Y (nest3 Ω ω))=0 ∨
      inversionCount3 (sampleValues X (nest3 Ω ω)) (sampleValues Y (nest3 Ω ω))=3)
  have he := count3_eq_inversions X Y ω hxω hyω
  have hh0 : countFin X Y edges3 ω=0 ↔ countNat X Y edges3 ω=0 := by
    rw [Fin.ext_iff]; rfl
  have hh3 : countFin X Y edges3 ω=3 ↔ countNat X Y edges3 ω=3 := by
    rw [Fin.ext_iff]; rfl
  simp only [sampleValues_nest3,hh0,hh3,he]

/-- The exact actual four-iid inversion-count probability law in nested
fourfold-product form. The measurable equivalence evaluates coordinates in
order 0,1,2,3 (nest4_apply). -/
def fourLawNested {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) (k : Fin 7) : ℝ :=
    (μ.prod (iid3 μ)).real {z | countFin X Y edges4 ((nest4 Ω).symm z)=k}

lemma fourLawNested_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) : fourLawNested μ X Y = fourLaw μ X Y := by
  funext k
  unfold fourLawNested fourLaw countLaw
  rw [← (nest4_preserving μ).map_eq]
  simp only [measureReal_def,MeasurableEquiv.map_apply]
  congr 1

lemma fourLaw_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→ℝ) (k : Fin 7) :
    0 ≤ fourLawNested μ X Y k := measureReal_nonneg

lemma fourLaw_sum_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hXm : Measurable X) (hYm : Measurable Y) :
    ∑ k,fourLawNested μ X Y k=1 := by
  rw [fourLawNested_eq μ X Y]
  exact countLaw_sum μ X Y hXm hYm edges4

/-- Actual PSD copula four-point stability: no structural reduction is an
assumption. The count is the number of discordant unordered pairs of four iid
observations from the copula, and the seven-bin TV uses the flat inversion law.
-/
theorem psd_four_iid_stability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω,X ω∈Set.Ico 0 1) (hy : ∀ ω,Y ω∈Set.Ico 0 1)
    (hX : ∀ a b : ℝ,a∈Set.Icc 0 1 → b∈Set.Icc 0 1 → a≤b →
      μ.real {ω | a≤X ω ∧ X ω<b}=b-a)
    (hY : ∀ a b : ℝ,a∈Set.Icc 0 1 → b∈Set.Icc 0 1 → a≤b →
      μ.real {ω | a≤Y ω ∧ Y ω<b}=b-a)
    (hS : CopulaSymmetric μ X Y) (hP : CopulaPositive μ X Y) :
    16*(∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,(strictCDF μ X Y x y-x*y)^2) ≤
      FourPointCertificate.fourTV (fourLawNested μ X Y) := by
  let E := ∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,(strictCDF μ X Y x y-x*y)^2
  have hs := sharp18_inversion_count3 μ X Y hXm hYm hx hy hX hY hS hP
  rw [← threeEndProb_eq_actual μ X Y hx hy hX hY] at hs
  have hε : 9*E ≤ threeEndProb μ X Y/2-1/6 := by
    unfold E
    linarith
  rw [fourLawNested_eq μ X Y]
  exact FourPointCertificate.psd_count_stability (fourLaw μ X Y)
    (countLaw_sum μ X Y hXm hYm edges4) E (threeEndProb μ X Y/2-1/6)
    (1-meanEdge μ (discord X Y)*2) hε (actual_four_three_excess μ X Y hXm hYm)


/-- Conventional discordance count written from the six unordered rank pairs. -/
def inversionCount4 (x y : Fin 4→ℝ) : ℕ :=
  ∑ k : Fin 6, if (x (edges4 k).1 < x (edges4 k).2 ↔ y (edges4 k).1 < y (edges4 k).2) then 0 else 1

lemma count4_eq_inversions {Ω : Type*} (X Y : Ω→ℝ) (ω : Fin 4→Ω)
    (hx : Function.Injective (fun i => X (ω i))) (hy : Function.Injective (fun i => Y (ω i))) :
    countNat X Y edges4 ω = inversionCount4 (fun i => X (ω i)) (fun i => Y (ω i)) := by
  unfold countNat inversionCount4
  apply Finset.sum_congr rfl
  intro k _
  have hn : (edges4 k).1≠(edges4 k).2 := by fin_cases k <;> decide
  rw [dNat_tiefree X Y (ω (edges4 k).1) (ω (edges4 k).2) (fun e => hn (hx e)) (fun e => hn (hy e))]
  
lemma fourLawNested_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hXm : Measurable X) (hYm : Measurable Y) :
    (∑ k : Fin 7, (k.val:ℝ)*fourLawNested μ X Y k) = 6*meanEdge μ (discord X Y) := by
  rw [fourLawNested_eq μ X Y]
  unfold fourLaw
  rw [← count_integral μ X Y hXm hYm edges4 (fun k => (k.val:ℝ))]
  simp_rw [← sumEdges_eq_count]
  exact sumEdges4_mean μ (discord X Y) (discord_measurable X Y hXm hYm) (discord_bound X Y)

theorem fourLawNested_tau {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ) (hXm : Measurable X) (hYm : Measurable Y) :
    1-(∑ k : Fin 7, (k.val:ℝ)*fourLawNested μ X Y k)/3 = 1-2*meanEdge μ (discord X Y) := by
  rw [fourLawNested_mean μ X Y hXm hYm]
  ring

theorem fourLaw_actual_ranks {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hx : ∀ ω,X ω∈Set.Ico 0 1) (hy : ∀ ω,Y ω∈Set.Ico 0 1)
    (hX : ∀ a b : ℝ,a∈Set.Icc 0 1 → b∈Set.Icc 0 1 → a≤b →
      μ.real {ω | a≤X ω ∧ X ω<b}=b-a)
    (hY : ∀ a b : ℝ,a∈Set.Icc 0 1 → b∈Set.Icc 0 1 → a≤b →
      μ.real {ω | a≤Y ω ∧ Y ω<b}=b-a) (k : Fin 7) :
    fourLawNested μ X Y k =
      (μ.prod (iid3 μ)).real {z | inversionCount4 (fun i => X ((nest4 Ω).symm z i))
        (fun i => Y ((nest4 Ω).symm z i))=k.val} := by
  rw [fourLawNested_eq μ X Y]
  unfold fourLaw countLaw
  rw [← (nest4_preserving μ).map_eq]
  simp only [measureReal_def,MeasurableEquiv.map_apply]
  congr 1
  apply measure_congr
  filter_upwards [pi4_injective_ae μ X hx hX,pi4_injective_ae μ Y hy hY] with ω hxω hyω
  change (countFin X Y edges4 ω=k) =
      (inversionCount4 (fun i => X ((nest4 Ω).symm (nest4 Ω ω) i))
        (fun i => Y ((nest4 Ω).symm (nest4 Ω ω) i))=k.val)
  rw [MeasurableEquiv.symm_apply_apply]
  rw [Fin.ext_iff]
  change (countNat X Y edges4 ω=k.val) = _
  rw [count4_eq_inversions X Y ω hxω hyω]

#print axioms fourLaw_actual_ranks
#print axioms fourLawNested_tau
#print axioms pi4_injective_ae
#print axioms threeEndProb_eq_actual
#print axioms psd_four_iid_stability
end
end FourPointProduct

