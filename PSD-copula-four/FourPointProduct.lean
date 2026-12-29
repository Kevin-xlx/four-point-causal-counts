import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators
namespace FourPointProduct
noncomputable section

abbrev iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    Measure (Fin n → Ω) := Measure.pi (fun _ => μ)

def nest2 (Ω : Type*) [MeasurableSpace Ω] : (Fin 2→Ω) ≃ᵐ Ω×Ω :=
  MeasurableEquiv.piFinTwo (fun _ => Ω)

def nest3 (Ω : Type*) [MeasurableSpace Ω] : (Fin 3→Ω) ≃ᵐ Ω×Ω×Ω :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0).trans
    ((MeasurableEquiv.refl Ω).prodCongr (nest2 Ω))

def nest4 (Ω : Type*) [MeasurableSpace Ω] : (Fin 4→Ω) ≃ᵐ Ω×Ω×Ω×Ω :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0).trans
    ((MeasurableEquiv.refl Ω).prodCongr (nest3 Ω))

@[simp] lemma nest2_apply {Ω : Type*} [MeasurableSpace Ω] (ω : Fin 2→Ω) :
    nest2 Ω ω = (ω 0,ω 1) := rfl

@[simp] lemma nest3_apply {Ω : Type*} [MeasurableSpace Ω] (ω : Fin 3→Ω) :
    nest3 Ω ω = (ω 0,ω 1,ω 2) := rfl

@[simp] lemma nest4_apply {Ω : Type*} [MeasurableSpace Ω] (ω : Fin 4→Ω) :
    nest4 Ω ω = (ω 0,ω 1,ω 2,ω 3) := rfl

lemma nest2_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (nest2 Ω) (iid μ 2) (μ.prod μ) :=
  measurePreserving_piFinTwo (fun _ => μ)

lemma nest3_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (nest3 Ω) (iid μ 3) (μ.prod (μ.prod μ)) :=
  ((MeasurePreserving.id μ).prod (nest2_preserving μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ => μ) 0)

lemma nest4_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (nest4 Ω) (iid μ 4) (μ.prod (μ.prod (μ.prod μ))) :=
  ((MeasurePreserving.id μ).prod (nest3_preserving μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ => μ) 0)

lemma iid_perm_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Ω) σ) (iid μ n) (iid μ n) :=
  measurePreserving_piCongrLeft (fun _ => μ) σ

lemma iid_perm_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n→Ω)→ℝ) :
    (∫ ω,F (ω ∘ σ) ∂iid μ n) = ∫ ω,F ω ∂iid μ n := by
  have h := (iid_perm_preserving μ σ.symm).integral_comp' F
  have he (ω : Fin n→Ω) : (MeasurableEquiv.piCongrLeft (fun _ => Ω) σ.symm) ω = ω ∘ σ := by
    funext i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => Ω) ω (σ i)
    simpa using hh
  simpa only [he] using h

/- Small finite permutation witnesses, verified by kernel decision. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem perm4_triple : ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0=i ∧ σ 1=j ∧ σ 2=k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem perm4_quad : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    ∃ σ : Equiv.Perm (Fin 4), σ 0=i ∧ σ 1=j ∧ σ 2=k ∧ σ 3=l := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem perm3_triple : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
    ∃ σ : Equiv.Perm (Fin 3), σ 0=i ∧ σ 1=j ∧ σ 2=k := by decide +kernel


def dropLast {Ω : Type*} {n : ℕ} (ω : Fin (n+1)→Ω) : Fin n→Ω :=
  fun i => ω i.castSucc

lemma dropLast_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (dropLast : (Fin (n+1)→Ω)→(Fin n→Ω)) (iid μ (n+1)) (iid μ n) := by
  have p := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  have hp : MeasurePreserving (Prod.snd : Ω×(Fin n→Ω)→(Fin n→Ω)) (μ.prod (iid μ n)) (iid μ n) :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have h := hp.comp p
  convert h using 1
  funext ω i
  simp [dropLast,Function.comp_def,Fin.init]

lemma dropLast_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (F : (Fin n→Ω)→ℝ) (hF : Measurable F) :
    (∫ ω,F (dropLast ω) ∂iid μ (n+1))=∫ ω,F ω ∂iid μ n := by
  have h := integral_map (μ:=iid μ (n+1)) (dropLast_preserving μ n).measurable.aemeasurable (f:=F) hF.aestronglyMeasurable
  rw [(dropLast_preserving μ n).map_eq] at h
  exact h.symm

/-- Pair function on coordinates of actual iid tuples. -/
def edge {Ω : Type*} {n : ℕ} (D : Ω×Ω→ℝ) (i j : Fin n) (ω : Fin n→Ω) : ℝ :=
  D (ω i,ω j)

lemma edge_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : Ω×Ω→ℝ)
    (hD : Measurable D) (i j : Fin n) : Measurable (edge D i j) :=
  hD.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

lemma edge_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (D : Ω×Ω→ℝ)
    (hD : Measurable D) (hbound : ∀ z, |D z| ≤ 1) (i j : Fin n) :
    Integrable (edge D i j) (iid μ n) := by
  apply (integrable_const (1:ℝ)).mono' (edge_measurable D hD i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by simpa [edge,Real.norm_eq_abs] using hbound (ω i,ω j))

lemma edge_mul_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (D : Ω×Ω→ℝ)
    (hD : Measurable D) (hbound : ∀ z, |D z| ≤ 1) (i j k l : Fin n) :
    Integrable (fun ω => edge D i j ω * edge D k l ω) (iid μ n) := by
  apply (integrable_const (1:ℝ)).mono'
    ((edge_measurable D hD i j).mul (edge_measurable D hD k l)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hbound _) (hbound _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def meanEdge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω×Ω→ℝ) : ℝ :=
  ∫ z,D z ∂μ.prod μ

def overlap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω×Ω→ℝ) : ℝ :=
  ∫ ω,edge D (0:Fin 3) 1 ω * edge D 0 2 ω ∂iid μ 3

lemma iid3_mean01 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) :
    (∫ ω,edge D (0:Fin 3) 1 ω ∂iid μ 3)=meanEdge μ D := by
  calc
    _ = ∫ ω,edge D (0:Fin 2) 1 ω ∂iid μ 2 := dropLast_integral μ (edge D 0 1) (edge_measurable D hD 0 1)
    _ = _ := by
      rw [meanEdge,← (nest2_preserving μ).integral_comp' D]
      simp only [edge,nest2_apply]

lemma iid4_mean01 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) :
    (∫ ω,edge D (0:Fin 4) 1 ω ∂iid μ 4)=meanEdge μ D := by
  rw [← iid3_mean01 μ D hD,← dropLast_integral μ (edge D (0:Fin 3) 1) (edge_measurable D hD 0 1)]
  rfl

lemma iid4_overlap012 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) :
    (∫ ω,edge D (0:Fin 4) 1 ω * edge D 0 2 ω ∂iid μ 4)=overlap μ D := by
  unfold overlap
  rw [← dropLast_integral μ (fun ω => edge D (0:Fin 3) 1 ω * edge D 0 2 ω)
    ((edge_measurable D hD 0 1).mul (edge_measurable D hD 0 2))]
  rfl

lemma iid4_disjoint0123 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) :
    (∫ ω,edge D (0:Fin 4) 1 ω * edge D 2 3 ω ∂iid μ 4)=(meanEdge μ D)^2 := by
  unfold meanEdge
  rw [pow_two,← integral_prod_mul]
  let e : (Fin 4→Ω) ≃ᵐ (Ω×Ω)×(Ω×Ω) :=
    (nest4 Ω).trans MeasurableEquiv.prodAssoc.symm
  have hp : MeasurePreserving e (iid μ 4) ((μ.prod μ).prod (μ.prod μ)) :=
    ((measurePreserving_prodAssoc μ μ (μ.prod μ)).symm MeasurableEquiv.prodAssoc).comp (nest4_preserving μ)
  rw [← hp.integral_comp' (fun z => D z.1 * D z.2)]
  rfl

lemma iid4_mean_distinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) (i j : Fin 4) (hij : i≠j) :
    (∫ ω,edge D i j ω ∂iid μ 4)=meanEdge μ D := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 4,i≠k ∧ j≠k := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  obtain ⟨σ,hi,hj,hk⟩ := perm4_triple i j k hij hik hjk
  have he := iid_perm_integral μ σ (edge D 0 1)
  simpa [edge,Function.comp_def,hi,hj,iid4_mean01 μ D hD] using he.trans (iid4_mean01 μ D hD)

lemma iid3_mean_distinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) (i j : Fin 3) (hij : i≠j) :
    (∫ ω,edge D i j ω ∂iid μ 3)=meanEdge μ D := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3,i≠k ∧ j≠k := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  obtain ⟨σ,hi,hj,hk⟩ := perm3_triple i j k hij hik hjk
  have he := iid_perm_integral μ σ (edge D 0 1)
  have he' := he.trans (iid3_mean01 μ D hD)
  simpa [edge,Function.comp_def,hi,hj] using he'

lemma iid4_overlap_distinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (hD : Measurable D) (i j k : Fin 4)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D i j ω*edge D i k ω ∂iid μ 4)=overlap μ D := by
  obtain ⟨σ,hi,hj,hk⟩ := perm4_triple i j k hij hik hjk
  have he := iid_perm_integral μ σ (fun ω => edge D 0 1 ω*edge D 0 2 ω)
  have he' := he.trans (iid4_overlap012 μ D hD)
  simpa [edge,Function.comp_def,hi,hj,hk] using he'

lemma iid3_overlap_distinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D i j ω*edge D i k ω ∂iid μ 3)=overlap μ D := by
  obtain ⟨σ,hi,hj,hk⟩ := perm3_triple i j k hij hik hjk
  have he := iid_perm_integral μ σ (fun ω => edge D 0 1 ω*edge D 0 2 ω)
  simpa [edge,Function.comp_def,hi,hj,hk,overlap] using he

lemma iid4_disjoint_distinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω×Ω→ℝ) (i j k l : Fin 4)
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    (∫ ω,edge D i j ω*edge D k l ω ∂iid μ 4)=(meanEdge μ D)^2 := by
  obtain ⟨σ,hi,hj,hk,hl⟩ := perm4_quad i j k l hij hik hil hjk hjl hkl
  have he := iid_perm_integral μ σ (fun ω => edge D 0 1 ω*edge D 2 3 ω)
  have he' := he.trans (iid4_disjoint0123 μ D)
  simpa [edge,Function.comp_def,hi,hj,hk,hl] using he'

#print axioms iid4_disjoint_distinct
#print axioms iid4_overlap_distinct

#print axioms nest4_preserving
#print axioms iid_perm_integral
#print axioms perm4_quad
end
end FourPointProduct

