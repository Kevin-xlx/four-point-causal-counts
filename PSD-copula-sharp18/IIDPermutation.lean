import IIDTriples

open MeasureTheory Filter
namespace VoyagerIID
open VoyagerRankWedge
noncomputable section

def swap01Equiv (Ω : Type*) [MeasurableSpace Ω] : Triple Ω ≃ᵐ Triple Ω :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Ω)).trans MeasurableEquiv.prodAssoc)

def swap12Equiv (Ω : Type*) [MeasurableSpace Ω] : Triple Ω ≃ᵐ Triple Ω :=
  (MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodComm

@[simp] lemma swap01_apply {Ω : Type*} [MeasurableSpace Ω] (x : Triple Ω) :
    swap01Equiv Ω x=(x.2.1,x.1,x.2.2) := rfl

@[simp] lemma swap12_apply {Ω : Type*} [MeasurableSpace Ω] (x : Triple Ω) :
    swap12Equiv Ω x=(x.1,x.2.2,x.2.1) := rfl

lemma iid_swap01_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (swap01Equiv Ω) (iid3 μ) (iid3 μ) := by
  have ha := measurePreserving_prodAssoc μ μ μ
  have hb := MeasurePreserving.prod
    (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)) (MeasurePreserving.id μ)
  exact ha.comp (hb.comp (ha.symm MeasurableEquiv.prodAssoc))

lemma iid_swap12_preserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (swap12Equiv Ω) (iid3 μ) (iid3 μ) :=
  MeasurePreserving.prod (MeasurePreserving.id μ) (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))

lemma K_flip (x y : Fin 3 → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    (i j : Fin 3) (hij : i≠j) :
    K x y i j=K x y j i := by
  classical
  unfold K
  congr 1
  exact propext (agree_swap x y hx hy hij)

def wedge0 {Ω : Type*} (X Y : Ω→ℝ) (ω : Triple Ω) : ℝ :=
  K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 0 1 *
    K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 0 2

def wedge1 {Ω : Type*} (X Y : Ω→ℝ) (ω : Triple Ω) : ℝ :=
  K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 0 1 *
    K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 1 2

def wedge2 {Ω : Type*} (X Y : Ω→ℝ) (ω : Triple Ω) : ℝ :=
  K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 0 2 *
    K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 1 2

lemma wedge0_swap01 {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω→ℝ) (ω : Triple Ω)
    (hx : Function.Injective (fun i => X (pick ω i))) (hy : Function.Injective (fun i => Y (pick ω i))) :
    wedge0 X Y (swap01Equiv Ω ω)=wedge1 X Y ω := by
  have h1 : K (fun i => X (pick (swap01Equiv Ω ω) i)) (fun i => Y (pick (swap01Equiv Ω ω) i)) 0 1 =
      K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 1 0 := by
    unfold K Agree
    simp only [pick0,pick1,swap01_apply]
  have h2 : K (fun i => X (pick (swap01Equiv Ω ω) i)) (fun i => Y (pick (swap01Equiv Ω ω) i)) 0 2 =
      K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 1 2 := by
    unfold K Agree
    simp only [pick0,pick1,pick2,swap01_apply]
  unfold wedge0 wedge1
  rw [h1,h2,K_flip _ _ hx hy 1 0 (by decide)]

lemma wedge1_swap12 {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω→ℝ) (ω : Triple Ω)
    (hx : Function.Injective (fun i => X (pick ω i))) (hy : Function.Injective (fun i => Y (pick ω i))) :
    wedge1 X Y (swap12Equiv Ω ω)=wedge2 X Y ω := by
  have h1 : K (fun i => X (pick (swap12Equiv Ω ω) i)) (fun i => Y (pick (swap12Equiv Ω ω) i)) 0 1 =
      K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 0 2 := by
    unfold K Agree
    simp only [pick0,pick1,pick2,swap12_apply]
  have h2 : K (fun i => X (pick (swap12Equiv Ω ω) i)) (fun i => Y (pick (swap12Equiv Ω ω) i)) 1 2 =
      K (fun i => X (pick ω i)) (fun i => Y (pick ω i)) 2 1 := by
    unfold K Agree
    simp only [pick0,pick1,pick2,swap12_apply]
  unfold wedge1 wedge2
  rw [h1,h2,K_flip _ _ hx hy 2 1 (by decide)]

theorem iid_wedge_expectations_equal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω→ℝ)
    (hx : ∀ᵐ ω ∂iid3 μ, Function.Injective (fun i => X (pick ω i)))
    (hy : ∀ᵐ ω ∂iid3 μ, Function.Injective (fun i => Y (pick ω i))) :
    (∫ ω,wedge0 X Y ω ∂iid3 μ) = (∫ ω,wedge1 X Y ω ∂iid3 μ) ∧
    (∫ ω,wedge1 X Y ω ∂iid3 μ) = (∫ ω,wedge2 X Y ω ∂iid3 μ) := by
  constructor
  · rw [← (iid_swap01_preserving μ).integral_comp' (wedge0 X Y)]
    apply integral_congr_ae
    filter_upwards [hx,hy] with ω h1 h2
    exact wedge0_swap01 X Y ω h1 h2
  · rw [← (iid_swap12_preserving μ).integral_comp' (wedge1 X Y)]
    apply integral_congr_ae
    filter_upwards [hx,hy] with ω h1 h2
    exact wedge1_swap12 X Y ω h1 h2

#print axioms iid_wedge_expectations_equal
end
end VoyagerIID

