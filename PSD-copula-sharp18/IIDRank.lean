import IIDTriples
import CopulaMain
import IIDPermutation

open MeasureTheory Filter
open scoped BigOperators
namespace VoyagerIID
open PSDWedge VoyagerGridProbability VoyagerCheckerboard VoyagerRankWedge

attribute [local instance] Classical.propDecidable

/-- Measurability of equivalence of two measurable predicates. -/
theorem measurableSet_iff_pred {Ω : Type*} [MeasurableSpace Ω] (P Q : Ω → Prop)
    (hp : MeasurableSet {ω | P ω}) (hq : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω ↔ Q ω} := by
  have he : {ω | P ω ↔ Q ω} =
    ({ω | P ω} ∩ {ω | Q ω}) ∪ ({ω | P ω}ᶜ ∩ {ω | Q ω}ᶜ) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,Set.mem_compl_iff]
    tauto
  rw [he]
  exact (hp.inter hq).union (hp.compl.inter hq.compl)

def sampleValues {Ω : Type*} (X : Ω → ℝ) (ω : Triple Ω) (i : Fin 3) : ℝ :=
  X (pick ω i)

theorem sampleValues_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) (i : Fin 3) : Measurable (fun ω => sampleValues X ω i) :=
  hX.comp (measurable_pick i)

noncomputable def sampleK {Ω : Type*} (X Y : Ω → ℝ) (ω : Triple Ω) (i j : Fin 3) :=
  K (sampleValues X ω) (sampleValues Y ω) i j

theorem measurable_sampleK {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (i j : Fin 3) :
    Measurable (fun ω => sampleK X Y ω i j) := by
  unfold sampleK K Agree
  apply Measurable.ite
  · exact measurableSet_iff_pred _ _
      (measurableSet_lt (sampleValues_measurable hX i) (sampleValues_measurable hX j))
      (measurableSet_lt (sampleValues_measurable hY i) (sampleValues_measurable hY j))
  · exact measurable_const
  · exact measurable_const

noncomputable def sampleWedge {Ω : Type*} (X Y : Ω → ℝ) (ω : Triple Ω) (i j k : Fin 3) :=
  sampleK X Y ω i k * sampleK X Y ω j k

theorem sampleWedge_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (i j k : Fin 3) :
    Integrable (fun ω => sampleWedge X Y ω i j k) (iid3 μ) := by
  have hmeas : Measurable (fun ω => sampleWedge X Y ω i j k) :=
    (measurable_sampleK hX hY i k).mul (measurable_sampleK hX hY j k)
  refine (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs,sampleWedge,abs_mul,sampleK,sampleK,K_abs_one,K_abs_one,one_mul])

theorem iid_extreme_measurable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {ω | VoyagerRankWedge.Extreme (sampleValues X ω) (sampleValues Y ω)} := by
  have hEq1 (i j : Fin 3) : MeasurableSet {ω | sampleValues X ω i < sampleValues X ω j ↔
      sampleValues Y ω i < sampleValues Y ω j} :=
    measurableSet_iff_pred _ _
      (measurableSet_lt (sampleValues_measurable hX i) (sampleValues_measurable hX j))
      (measurableSet_lt (sampleValues_measurable hY i) (sampleValues_measurable hY j))
  have hEq2 (i j : Fin 3) : MeasurableSet {ω | sampleValues X ω i < sampleValues X ω j ↔
      sampleValues Y ω j < sampleValues Y ω i} :=
    measurableSet_iff_pred _ _
      (measurableSet_lt (sampleValues_measurable hX i) (sampleValues_measurable hX j))
      (measurableSet_lt (sampleValues_measurable hY j) (sampleValues_measurable hY i))
  have he : {ω | VoyagerRankWedge.Extreme (sampleValues X ω) (sampleValues Y ω)} =
      (⋂ i : Fin 3, ⋂ j : Fin 3, {ω | sampleValues X ω i < sampleValues X ω j ↔
        sampleValues Y ω i < sampleValues Y ω j}) ∪
      (⋂ i : Fin 3, ⋂ j : Fin 3, {ω | sampleValues X ω i < sampleValues X ω j ↔
        sampleValues Y ω j < sampleValues Y ω i}) := by
    ext ω
    simp [VoyagerRankWedge.Extreme]
  rw [he]
  exact (MeasurableSet.iInter (fun i => MeasurableSet.iInter (hEq1 i))).union
    (MeasurableSet.iInter (fun i => MeasurableSet.iInter (hEq2 i)))

theorem measurable_eq_fin {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {a b : Ω → Fin m}
    (ha : Measurable a) (hb : Measurable b) : MeasurableSet {ω | a ω=b ω} := by
  have he : {ω | a ω=b ω} = ⋃ k : Fin m, {ω | a ω=k} ∩ {ω | b ω=k} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨b ω,h,rfl⟩,fun ⟨k,h1,h2⟩ => h1.trans h2.symm⟩
  rw [he]
  exact MeasurableSet.iUnion (fun k => (ha (measurableSet_singleton k)).inter (hb (measurableSet_singleton k)))

theorem sample_grid_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} (hX : Measurable X)
    {m : ℕ} (hm : 0<m) (i : Fin 3) :
    Measurable (fun ω => gridLabel hm (sampleValues X ω i)) :=
  (gridLabel_measurable hm).comp (sampleValues_measurable hX i)

theorem iid_grid_labels_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} (hX : Measurable X)
    {m : ℕ} (hm : 0<m) :
    Measurable (fun ω => labels (fun i => gridLabel hm (sampleValues X ω i))) := by
  unfold labels
  exact (sample_grid_measurable hX hm 0).prodMk
    ((sample_grid_measurable hX hm 1).prodMk (sample_grid_measurable hX hm 2))

/-- Complete iid rank approximation once permutation-invariance of the three
integrated wedge orientations has been established. -/
theorem iid_rank_grid_error_of_exchangeability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (hfg : ∫ ω, sampleWedge X Y ω 1 2 0 ∂iid3 μ = ∫ ω, sampleWedge X Y ω 0 2 1 ∂iid3 μ)
    (hfh : ∫ ω, sampleWedge X Y ω 1 2 0 ∂iid3 μ = ∫ ω, sampleWedge X Y ω 0 1 2 ∂iid3 μ)
    (m : ℕ) (hm : 0<m) :
    |(iid3 μ).real {ω | VoyagerRankWedge.Extreme (sampleValues X ω) (sampleValues Y ω)} -
      (1+3*massTensorContraction (copulaGridMass μ X Y m))/4| ≤ 6/(m:ℝ) := by
  classical
  unfold copulaGridMass
  simp only [dif_pos hm]
  let a : Triple Ω → Fin 3 → Fin m := fun ω i => gridLabel hm (sampleValues X ω i)
  let b : Triple Ω → Fin 3 → Fin m := fun ω i => gridLabel hm (sampleValues Y ω i)
  let f : Triple Ω → ℝ := fun ω => sampleWedge X Y ω 1 2 0
  let g : Triple Ω → ℝ := fun ω => sampleWedge X Y ω 0 2 1
  let h : Triple Ω → ℝ := fun ω => sampleWedge X Y ω 0 1 2
  have hxi := iid_injective_ae μ X hx hX
  have hyi := iid_injective_ae μ Y hy hY
  have fa : f =ᵐ[iid3 μ] fun ω => K (sampleValues X ω) (sampleValues Y ω) 0 1 *
      K (sampleValues X ω) (sampleValues Y ω) 0 2 := by
    filter_upwards [hxi,hyi] with ω hxiω hyiω
    have hswap (i j : Fin 3) (hij : i≠j) :
      K (sampleValues X ω) (sampleValues Y ω) j i=K (sampleValues X ω) (sampleValues Y ω) i j := by
      unfold K
      rw [← agree_swap (sampleValues X ω) (sampleValues Y ω) hxiω hyiω hij]
    unfold f sampleWedge sampleK
    rw [hswap 0 1 (by decide),hswap 0 2 (by decide)]
  have ga : g =ᵐ[iid3 μ] fun ω => K (sampleValues X ω) (sampleValues Y ω) 0 1 *
      K (sampleValues X ω) (sampleValues Y ω) 1 2 := by
    filter_upwards [hxi,hyi] with ω hxiω hyiω
    unfold g sampleWedge sampleK K
    rw [← agree_swap (sampleValues X ω) (sampleValues Y ω) hxiω hyiω (by decide : (1:Fin 3)≠2)]
  exact rank_grid_probability_error (iid3 μ) m hm _ _ a b _ hxi hyi
    (Filter.Eventually.of_forall (iid_label_respects_cells X hx hm))
    (Filter.Eventually.of_forall (iid_label_respects_cells Y hy hm))
    (fun i j hij k => (iid_uniform_pair_grid_mass μ X hx hX hm i j hij k).le)
    (fun i j hij k => (iid_uniform_pair_grid_mass μ Y hy hY hm i j hij k).le)
    ((((measurable_eq_fin (sample_grid_measurable hXm hm 0) (sample_grid_measurable hXm hm 2)).union
       (measurable_eq_fin (sample_grid_measurable hXm hm 1) (sample_grid_measurable hXm hm 2))).union
       (measurable_eq_fin (sample_grid_measurable hYm hm 0) (sample_grid_measurable hYm hm 2))).union
       (measurable_eq_fin (sample_grid_measurable hYm hm 1) (sample_grid_measurable hYm hm 2)))
    (fun i j => (iid_grid_labels_measurable hXm hm (measurableSet_singleton i)).inter
      (iid_grid_labels_measurable hYm hm (measurableSet_singleton j)))
    (iid_grid_joint_mass μ (gridLabel hm ∘ X) (gridLabel hm ∘ Y))
    (iid_extreme_measurable hXm hYm) f g h fa ga (Filter.Eventually.of_forall (fun _ => rfl))
    (sampleWedge_integrable μ hXm hYm 1 2 0) (sampleWedge_integrable μ hXm hYm 0 2 1)
    (sampleWedge_integrable μ hXm hYm 0 1 2) hfg hfh

/-- The iid approximation without any exchangeability hypothesis: permutation
invariance is supplied by the actual iid product-measure theorem. -/
theorem iid_rank_grid_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (m : ℕ) (hm : 0<m) :
    |(iid3 μ).real {ω | VoyagerRankWedge.Extreme (sampleValues X ω) (sampleValues Y ω)} -
      (1+3*massTensorContraction (copulaGridMass μ X Y m))/4| ≤ 6/(m:ℝ) := by
  have hxi := iid_injective_ae μ X hx hX
  have hyi := iid_injective_ae μ Y hy hY
  have heq := iid_wedge_expectations_equal μ X Y hxi hyi
  have h0 : (∫ ω, sampleWedge X Y ω 1 2 0 ∂iid3 μ) = ∫ ω,wedge0 X Y ω ∂iid3 μ := by
    apply integral_congr_ae
    filter_upwards [hxi,hyi] with ω hxω hyω
    unfold sampleWedge sampleK sampleValues wedge0
    rw [K_flip _ _ hxω hyω 1 0 (by decide),K_flip _ _ hxω hyω 2 0 (by decide)]
  have h1 : (∫ ω, sampleWedge X Y ω 0 2 1 ∂iid3 μ) = ∫ ω,wedge1 X Y ω ∂iid3 μ := by
    apply integral_congr_ae
    filter_upwards [hxi,hyi] with ω hxω hyω
    unfold sampleWedge sampleK sampleValues wedge1
    rw [K_flip _ _ hxω hyω 2 1 (by decide)]
  exact iid_rank_grid_error_of_exchangeability μ X Y hXm hYm hx hy hX hY
    (h0.trans (heq.1.trans h1.symm)) (h0.trans (heq.1.trans heq.2)) m hm

/-- The sharp coefficient-18 inequality for genuine independent triples from a
symmetric positive copula. Uniform marginals, symmetry, and positivity are the
mathematical hypotheses; the finite theorem, all approximation bounds, and
iid exchangeability are proved in the imported modules. -/
theorem sharp18_iid_copula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hx : ∀ ω, X ω ∈ Set.Ico 0 1) (hy : ∀ ω, Y ω ∈ Set.Ico 0 1)
    (hX : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b} = b-a)
    (hY : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ Y ω ∧ Y ω < b} = b-a)
    (hS : CopulaSymmetric μ X Y) (hP : CopulaPositive μ X Y) :
    1/3+18*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (strictCDF μ X Y x y-x*y)^2) ≤
      (iid3 μ).real {ω | VoyagerRankWedge.Extreme (sampleValues X ω) (sampleValues Y ω)} := by
  exact sharp18_copula_from_rank μ X Y hXm hYm hx hy hX hY hS hP _
    (iid_rank_grid_error μ X Y hXm hYm hx hy hX hY)

#print axioms iid_rank_grid_error
#print axioms sharp18_iid_copula
end VoyagerIID
