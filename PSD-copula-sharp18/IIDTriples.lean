import CopulaLabels
import GridWedgeProbability
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal
namespace VoyagerIID

open PSDWedge VoyagerGridProbability VoyagerCheckerboard VoyagerRankWedge

abbrev Triple (Ω : Type*) := Ω × Ω × Ω
noncomputable abbrev iid3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Triple Ω) :=
  μ.prod (μ.prod μ)

def pick {Ω : Type*} (ω : Triple Ω) (i : Fin 3) : Ω :=
  if i=0 then ω.1 else if i=1 then ω.2.1 else ω.2.2

@[simp] theorem pick0 {Ω : Type*} (ω : Triple Ω) : pick ω 0=ω.1 := by simp [pick]
@[simp] theorem pick1 {Ω : Type*} (ω : Triple Ω) : pick ω 1=ω.2.1 := by simp [pick]
@[simp] theorem pick2 {Ω : Type*} (ω : Triple Ω) : pick ω 2=ω.2.2 := by simp [pick]

theorem measurable_pick {Ω : Type*} [MeasurableSpace Ω] (i : Fin 3) :
    Measurable (fun ω : Triple Ω => pick ω i) := by
  fin_cases i
  · simpa using (measurable_fst : Measurable (Prod.fst : Triple Ω → Ω))
  · simpa using (measurable_fst.comp measurable_snd : Measurable (fun ω : Triple Ω => ω.2.1))
  · simpa using (measurable_snd.comp measurable_snd : Measurable (fun ω : Triple Ω => ω.2.2))

/-- Each coordinate projection transports base almost-everywhere conditions. -/
theorem ae_pick {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Prop) (hp : ∀ᵐ ω ∂μ,p ω) :
    ∀ᵐ z ∂iid3 μ, ∀ i : Fin 3, p (pick z i) := by
  have h0 : ∀ᵐ z ∂iid3 μ, p z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ.prod μ)).tendsto_ae.eventually hp
  have h1sub : ∀ᵐ z ∂μ.prod μ, p z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually hp
  have h2sub : ∀ᵐ z ∂μ.prod μ, p z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually hp
  have h1 : ∀ᵐ z ∂iid3 μ, p z.2.1 :=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ.prod μ)).tendsto_ae.eventually h1sub
  have h2 : ∀ᵐ z ∂iid3 μ, p z.2.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ.prod μ)).tendsto_ae.eventually h2sub
  filter_upwards [h0,h1,h2] with z z0 z1 z2
  intro i
  fin_cases i <;> simp_all

/-- Independent triples of just the base cell labels: exact factored cell mass. -/
theorem iid_grid_joint_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (a b : Ω → Fin m)
    (i j : Fin m × Fin m × Fin m) :
    (iid3 μ).real {ω | labels (fun k => a (pick ω k))=i ∧ labels (fun k => b (pick ω k))=j} =
      cellMass μ a b i.1 j.1 * cellMass μ a b i.2.1 j.2.1 * cellMass μ a b i.2.2 j.2.2 := by
  rcases i with ⟨i0,i1,i2⟩
  rcases j with ⟨j0,j1,j2⟩
  let E₀ := {ω | a ω=i0 ∧ b ω=j0}
  let E₁ := {ω | a ω=i1 ∧ b ω=j1}
  let E₂ := {ω | a ω=i2 ∧ b ω=j2}
  have hs : {ω | labels (fun k => a (pick ω k))=(i0,i1,i2) ∧ labels (fun k => b (pick ω k))=(j0,j1,j2)} =
      E₀ ×ˢ (E₁ ×ˢ E₂) := by
    ext ω
    simp only [labels,pick0,pick1,pick2,Set.mem_setOf_eq,Prod.mk.injEq,Set.mem_prod,E₀,E₁,E₂]
    tauto
  rw [hs,measureReal_def,Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul]
  simp [cellMass,measureReal_def,E₀,E₁,E₂,mul_assoc]

/-- Each of the three possible collisions of a pair of independent labels has
exact probability equal to the square of its single-label mass. -/
theorem iid_pair_grid_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (a : Ω → Fin m)
    (i j : Fin 3) (hij : i<j) (k : Fin m) :
    (iid3 μ).real {ω | a (pick ω i)=k ∧ a (pick ω j)=k} =
      (μ.real {ω | a ω=k})^2 := by
  let E := {ω | a ω=k}
  have hc : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hs : {ω : Triple Ω | a (pick ω 0)=k ∧ a (pick ω 1)=k} =
      E ×ˢ (E ×ˢ (Set.univ : Set Ω)) := by ext ω; simp [E]
    rw [hs,measureReal_def,Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,ENNReal.toReal_mul,pow_two]
    rfl
  · have hs : {ω : Triple Ω | a (pick ω 0)=k ∧ a (pick ω 2)=k} =
      E ×ˢ ((Set.univ : Set Ω) ×ˢ E) := by ext ω; simp [E]
    rw [hs,measureReal_def,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul,ENNReal.toReal_mul,pow_two]
    rfl
  · have hs : {ω : Triple Ω | a (pick ω 1)=k ∧ a (pick ω 2)=k} =
      (Set.univ : Set Ω) ×ˢ (E ×ˢ E) := by ext ω; simp [E]
    rw [hs,measureReal_def,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul,ENNReal.toReal_mul,pow_two]
    rfl

theorem iid_uniform_pair_grid_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hs : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hU : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a)
    {m : ℕ} (hm : 0<m) (i j : Fin 3) (hij : i<j) (k : Fin m) :
    (iid3 μ).real {ω | gridLabel hm (X (pick ω i))=k ∧ gridLabel hm (X (pick ω j))=k}
      = 1/(m:ℝ)^2 := by
  rw [iid_pair_grid_mass μ (fun ω => gridLabel hm (X ω)) i j hij k,gridLabel_uniform μ X hs hU hm k]
  ring

/-- Uniform marginal samples are tie-free. The proof uses collisions in every
uniform grid rather than any density assumption. -/
theorem iid_pair_tie_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hs : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hU : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a)
    (i j : Fin 3) (hij : i<j) :
    iid3 μ {ω | X (pick ω i)=X (pick ω j)}=0 := by
  let E : Set (Triple Ω) := {ω | X (pick ω i)=X (pick ω j)}
  have hbound (m : ℕ) (hm : 0<m) : (iid3 μ).real E ≤ 1/(m:ℝ) := by
    let a : Triple Ω → Fin m := fun ω => gridLabel hm (X (pick ω i))
    let b : Triple Ω → Fin m := fun ω => gridLabel hm (X (pick ω j))
    have hc : E ⊆ {ω | a ω=b ω} := by
      intro ω hω
      change gridLabel hm (X (pick ω i))=gridLabel hm (X (pick ω j))
      exact congrArg (gridLabel hm) hω
    exact (measureReal_mono hc).trans (collision_bound (iid3 μ) m hm a b
      (fun k => (iid_uniform_pair_grid_mass μ X hs hU hm i j hij k).le))
  have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in atTop, (iid3 μ).real E ≤ 1/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  have hc : Tendsto (fun _ : ℕ => (iid3 μ).real E) atTop (𝓝 ((iid3 μ).real E)) := tendsto_const_nhds
  have hle : (iid3 μ).real E ≤ 0 := le_of_tendsto_of_tendsto hc hlim hevent
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hle measureReal_nonneg)

theorem iid_injective_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hs : ∀ ω, X ω ∈ Set.Ico 0 1)
    (hU : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a ≤ b →
      μ.real {ω | a ≤ X ω ∧ X ω < b}=b-a) :
    ∀ᵐ ω ∂iid3 μ, Function.Injective (fun i => X (pick ω i)) := by
  have h01 : ∀ᵐ ω ∂iid3 μ, X (pick ω 0)≠X (pick ω 1) :=
    ae_iff.mpr (by simpa using iid_pair_tie_null μ X hs hU 0 1 (by decide))
  have h02 : ∀ᵐ ω ∂iid3 μ, X (pick ω 0)≠X (pick ω 2) :=
    ae_iff.mpr (by simpa using iid_pair_tie_null μ X hs hU 0 2 (by decide))
  have h12 : ∀ᵐ ω ∂iid3 μ, X (pick ω 1)≠X (pick ω 2) :=
    ae_iff.mpr (by simpa using iid_pair_tie_null μ X hs hU 1 2 (by decide))
  filter_upwards [h01,h02,h12] with ω a b c
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals first | exact False.elim (a he) | exact False.elim (a he.symm) |
    exact False.elim (b he) | exact False.elim (b he.symm) |
    exact False.elim (c he) | exact False.elim (c he.symm)

theorem iid_label_respects_cells {Ω : Type*} (X : Ω → ℝ) (hs : ∀ ω, X ω ∈ Set.Ico 0 1)
    {m : ℕ} (hm : 0<m) (ω : Triple Ω) :
    respectsCells (fun i => X (pick ω i)) (fun i => gridLabel hm (X (pick ω i))) :=
  respectsCells_of_cell_intervals hm _ _ (fun i => gridLabel_bounds hm (hs (pick ω i)))

end VoyagerIID
