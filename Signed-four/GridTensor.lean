import NSDGrid
open scoped BigOperators
namespace FourPointNSDGrid
open PSDWedge
noncomputable section
variable {m : ℕ} {A : Type*} (v : A → Fin m → ℝ) (d : ℝ)
def midC (d : ℝ) (i : Fin m) := ((i.val : ℝ)+1/2)*d-1/2
def mixS (a b : A) := ∑ i : Fin m, d * (prefixNat (v a) i.val * prefixNat (v b) i.val)
def mixM (a b : A) := ∑ i : Fin m, midC d i *
    ((prefixNat (v a) i.val + v a i/2) * v b i)

lemma mix_sym (hv : ∀ a, ∑ i, v a i = 0) (a b : A) :
    mixM v d a b + mixM v d b a = -mixS v d a b := by
  let g : ℕ → ℝ := fun k => (((k : ℝ) - 1/2)*d - 1/2) *
      prefixNat (v a) k * prefixNat (v b) k
  have hz : g 0 = 0 := by simp [g,prefixNat]
  have he : g m = 0 := by simp [g,prefixNat,Fin.isLt,hv]
  have ht : (∑ i : Fin m, (g (i.val+1) - g i.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (i+1) - g i) m,
      Finset.sum_range_sub, he, hz, sub_zero]
  rw [eq_neg_iff_add_eq_zero]
  unfold mixM mixS
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i _
  have ha := sub_eq_iff_eq_add.mp (prefixNat_succ (v a) i)
  have hb := sub_eq_iff_eq_add.mp (prefixNat_succ (v b) i)
  dsimp [g,midC]
  rw [ha,hb]
  push_cast
  ring

variable [Fintype A]
lemma double_contract (f : Fin m → ℝ) (u w : A → Fin m → ℝ) :
    (∑ i, ∑ j, f i*f j*((∑ a, u a i*u a j)*(∑ b, w b i*w b j))) =
    ∑ a, ∑ b, (∑ i, f i*(u a i*w b i))^2 := by
  let p := fun c : A × A => fun i => u c.1 i*w c.2 i
  have e (i j : Fin m) : (∑ c, p c i*p c j) =
      (∑ a, u a i*u a j)*(∑ b, w b i*w b j) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [p]
    ring
  have h := gram_contraction f p
  simp_rw [e] at h
  rw [Fintype.sum_prod_type] at h
  exact h

def cornerEnergy (Q : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) :=
  ∑ i, ∑ j, d*d*(cdfCell Q i j 0 0)^2
def mixK (Q : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) (i j : Fin m) :=
  midC d i*midC d j*cdfCell Q i j (1/2) (1/2)
def mixB (Q : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) :=
  ∑ i, ∑ j, mixK Q d i j * Q i j

theorem finite_mixed (Q : Matrix (Fin m) (Fin m) ℝ)
    (hv : ∀ a, ∑ i, v a i = 0) (hq : ∀ i j, Q i j = -(∑ a, v a i*v a j)) :
    cornerEnergy Q d ≤ 4*mixB Q d := by
  let f := fun a (i : Fin m) => prefixNat (v a) i.val
  let u := fun a (i : Fin m) => f a i + v a i/2
  have e : cornerEnergy Q d = ∑ a, ∑ b, (mixS v d a b)^2 := by
    refine Eq.trans ?_ (double_contract (fun _ => d) f f)
    unfold cornerEnergy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cdfCell_neg_gram Q v hq]
    simp only [cellPrimitive,zero_mul,add_zero,neg_sq,pow_two,f,prefixNat,massPrefix]
    ring
  have b : mixB Q d = ∑ a, ∑ b, (mixM v d a b)^2 := by
    refine Eq.trans ?_ (double_contract (midC d) u v)
    unfold mixB
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold mixK
    rw [cdfCell_neg_gram Q v hq,hq i j]
    have et (a : A) (k : Fin m) : cellPrimitive (v a) k (1/2) = u a k := by
      unfold cellPrimitive u f massPrefix prefixNat
      ring
    simp_rw [et]
    ring
  rw [e,b]
  exact FourPointNSDStructural.frobenius_sym_part_bound
    (mixS v d) (mixM v d) (mix_sym v d hv)
#print axioms finite_mixed
end
end FourPointNSDGrid
