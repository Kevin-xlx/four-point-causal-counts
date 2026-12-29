import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals
open scoped BigOperators

namespace PSDWedge
noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A]

/-- A trilinear moment, written with nested finite sums. -/
def moment (F : X → X → X → ℝ) (a b c : X → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, F x y z * a x * b y * c z

lemma moment_add (F G : X → X → X → ℝ) (a b c : X → ℝ) :
    moment (fun x y z => F x y z + G x y z) a b c =
      moment F a b c + moment G a b c := by
  simp only [moment, add_mul, Finset.sum_add_distrib]

lemma moment_one (a b c : X → ℝ) :
    moment (fun _ _ _ => 1) a b c =
      (∑ x, a x) * (∑ y, b y) * (∑ z, c z) := by
  simp only [moment, one_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x : X, ∑ z : X, ∑ y : X, a x * b y * c z := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    _ = ∑ z : X, ∑ x : X, ∑ y : X, a x * b y * c z := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro z _
      exact Finset.sum_comm

lemma moment_swap12 (F : X → X → X → ℝ) (a b c : X → ℝ) :
    moment (fun x y z => F y x z) a b c = moment F b a c := by
  unfold moment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

lemma moment_swap23 (F : X → X → X → ℝ) (a b c : X → ℝ) :
    moment (fun x y z => F x z y) a b c = moment F a c b := by
  unfold moment
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

lemma moment_rotate (F : X → X → X → ℝ) (a b c : X → ℝ) :
    moment (fun x y z => F y z x) a b c = moment F b c a := by
  calc
    _ = moment (fun x y z => F x z y) b a c := by
      exact moment_swap12 (fun x y z => F x z y) a b c
    _ = _ := moment_swap23 F b a c

/-- The cyclic identity for a signed wedge gives both the flat moment and the
leaf/center relation, without any probabilistic or analytic assumption. -/
theorem cyclic_moments (F : X → X → X → ℝ)
    (cyc : ∀ x y z, F x y z + F x z y + F y z x = 1)
    (a b c : X → ℝ) :
    moment F a b c + moment F a c b + moment F b c a =
      (∑ x, a x) * (∑ y, b y) * (∑ z, c z) := by
  calc
    _ = moment F a b c + moment (fun x y z => F x z y) a b c +
          moment (fun x y z => F y z x) a b c := by
      rw [moment_swap23 F a b c, moment_rotate F a b c]
    _ = moment (fun x y z => F x y z + F x z y + F y z x) a b c := by
      rw [moment_add, moment_add]
    _ = moment (fun _ _ _ => 1) a b c := by simp only [cyc]
    _ = _ := moment_one a b c

theorem flat_moment (F : X → X → X → ℝ)
    (cyc : ∀ x y z, F x y z + F x z y + F y z x = 1)
    (w : X → ℝ) (hw : ∑ x, w x = 1) :
    moment F w w w = 1 / 3 := by
  have h := cyclic_moments F cyc w w w
  rw [hw] at h
  linarith

theorem symmetric_moment (F : X → X → X → ℝ)
    (sym : ∀ x y z, F x y z = F y x z) (a b c : X → ℝ) :
    moment F a b c = moment F b a c := by
  calc
    _ = moment (fun x y z => F y x z) a b c := by
      unfold moment
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro z _
      rw [sym x y z]
    _ = _ := moment_swap12 F a b c

def features (w : X → ℝ) (v : A → X → ℝ) : Option A → X → ℝ
  | none => w
  | some a => v a

def score (F : X → X → X → ℝ) (w : X → ℝ) (v : A → X → ℝ) : ℝ :=
  ∑ a : Option A, ∑ b : Option A, ∑ c : Option A,
    (moment F (features w v a) (features w v b) (features w v c))^2

/-- Lower bound on the finite PSD tensor contraction, retaining the flat term
and all three terms containing two centered factors. -/
theorem sharp_tensor (F : X → X → X → ℝ)
    (cyc : ∀ x y z, F x y z + F x z y + F y z x = 1)
    (sym : ∀ x y z, F x y z = F y x z)
    (w : X → ℝ) (hw : ∑ x, w x = 1)
    (v : A → X → ℝ) (hv : ∀ a, ∑ x, v a x = 0) :
    score F w v ≥ 1/9 + (3/2) * ∑ a : A, ∑ b : A, (moment F (v a) (v b) w)^2 := by
  let M := fun a b => moment F (v a) (v b) w
  let N := fun a b => moment F (v a) w (v b)
  have hMN (a b : A) : M a b + N a b + N b a = 0 := by
    have h := cyclic_moments F cyc (v a) (v b) w
    rw [hv a, hv b, hw] at h
    simpa [M, N] using h
  have hsum : (∑ a : A, ∑ b : A, (M a b)^2) ≤
      4 * (∑ a : A, ∑ b : A, (N a b)^2) := by
    have hpair (a b : A) : (M a b)^2 ≤ 2*(N a b)^2 + 2*(N b a)^2 := by
      have heq : M a b = -(N a b + N b a) := by linarith [hMN a b]
      rw [heq]
      nlinarith [sq_nonneg (N a b - N b a)]
    calc
      _ ≤ ∑ a : A, ∑ b : A, (2*(N a b)^2 + 2*(N b a)^2) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        exact hpair a b
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := Finset.univ) (f := fun a b => (N b a)^2)]
        ring
  have hflat := flat_moment F cyc w hw
  have hsym (a b : A) : moment F w (v a) (v b) = N a b :=
    symmetric_moment F sym w (v a) (v b)
  have hnon1 : 0 ≤ ∑ a : A, (moment F w w (v a))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnon2 : 0 ≤ ∑ a : A, (moment F w (v a) w)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnon3 : 0 ≤ ∑ a : A, (moment F (v a) w w)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnon4 : 0 ≤ ∑ a : A, ∑ b : A, ∑ c : A, (moment F (v a) (v b) (v c))^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold score
  simp only [Fintype.sum_option, features, Finset.sum_add_distrib, hflat, hsym]
  change (1/3 : ℝ)^2 + (∑ a : A, (moment F (v a) w w)^2) +
    ((∑ a : A, (moment F w (v a) w)^2) + ∑ a : A, ∑ b : A, (M a b)^2) +
    ((∑ a : A, (moment F w w (v a))^2) + (∑ a : A, ∑ b : A, (N a b)^2) +
      ((∑ a : A, ∑ b : A, (N a b)^2) + ∑ a : A, ∑ b : A, ∑ c : A, (moment F (v a) (v b) (v c))^2)) ≥
    1/9 + (3/2) * (∑ a : A, ∑ b : A, (M a b)^2)
  linarith

/-- A finite Gram kernel contracts two copies of a vector to a sum of squares. -/
theorem gram_contraction (f : X → ℝ) (φ : A → X → ℝ) :
    (∑ x : X, ∑ y : X, f x * f y * (∑ a : A, φ a x * φ a y)) =
      ∑ a : A, (∑ x : X, f x * φ a x)^2 := by
  simp_rw [Finset.mul_sum, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x : X, ∑ a : A, ∑ y : X, f x * f y * (φ a x * φ a y) := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ x : X, ∑ y : X, f x * f y * (φ a x * φ a y) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring

/-- Each finite PSD copula kernel is represented using finitely many real features.
The sum-over-squares expression is derived explicitly from its triple contraction. -/
def gram (φ : A → X → ℝ) (x y : X) : ℝ := ∑ a : A, φ a x * φ a y

def tensorContraction (F : X → X → X → ℝ) (φ : A → X → ℝ) : ℝ :=
  ∑ x : X × X × X, ∑ y : X × X × X,
    F x.1 x.2.1 x.2.2 * F y.1 y.2.1 y.2.2 *
      (gram φ x.1 y.1 * gram φ x.2.1 y.2.1 * gram φ x.2.2 y.2.2)

/-- The tensor product of Gram kernels is the Gram kernel of product features. -/
lemma gram_product (φ : A → X → ℝ) (x y : X × X × X) :
    gram φ x.1 y.1 * gram φ x.2.1 y.2.1 * gram φ x.2.2 y.2.2 =
      ∑ a : A × A × A,
        (φ a.1 x.1 * φ a.2.1 x.2.1 * φ a.2.2 x.2.2) *
        (φ a.1 y.1 * φ a.2.1 y.2.1 * φ a.2.2 y.2.2) := by
  simp only [gram, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ c : A, ∑ a : A, ∑ b : A, φ a x.1 * φ a y.1 * (φ b x.2.1 * φ b y.2.1) * (φ c x.2.2 * φ c y.2.2) := by
      apply Finset.sum_congr rfl; intro c _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ c : A, ∑ b : A, φ a x.1 * φ a y.1 * (φ b x.2.1 * φ b y.2.1) * (φ c x.2.2 * φ c y.2.2) := Finset.sum_comm
    _ = ∑ a : A, ∑ b : A, ∑ c : A, φ a x.1 * φ a y.1 * (φ b x.2.1 * φ b y.2.1) * (φ c x.2.2 * φ c y.2.2) := by
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      ring

theorem tensor_expansion (F : X → X → X → ℝ) (φ : A → X → ℝ) :
    tensorContraction F φ =
      ∑ a : A, ∑ b : A, ∑ c : A, (moment F (φ a) (φ b) (φ c))^2 := by
  unfold tensorContraction
  simp_rw [gram_product]
  rw [gram_contraction (fun x : X × X × X => F x.1 x.2.1 x.2.2)
    (fun a : A × A × A => fun x : X × X × X => φ a.1 x.1 * φ a.2.1 x.2.1 * φ a.2.2 x.2.2)]
  simp only [moment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  congr 1
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro z _
  ring

/-- Main kernel theorem: for a finite Gram coupling, the signed wedge statistic
is at least 1/9 + 3/2 times the squared norm of the leaf-pair moment matrix. -/
theorem finite_gram_sharp (F : X → X → X → ℝ)
    (cyc : ∀ x y z, F x y z + F x z y + F y z x = 1)
    (sym : ∀ x y z, F x y z = F y x z)
    (w : X → ℝ) (hw : ∑ x, w x = 1)
    (v : A → X → ℝ) (hv : ∀ a, ∑ x, v a x = 0) :
    tensorContraction F (features w v) ≥
      1/9 + (3/2) * ∑ a : A, ∑ b : A, (moment F (v a) (v b) w)^2 := by
  rw [tensor_expansion]
  exact sharp_tensor F cyc sym w hw v hv

/-- The exact checkerboard wedge: conditional average over three independent
within-cell uniforms. Ties at the common center contribute 1/3 precisely
when all three bins coincide. -/
def gridSign (i j : ℕ) : ℝ := if i < j then -1 else if j < i then 1 else 0
def gridWedge (i j k : ℕ) : ℝ :=
  gridSign i k * gridSign j k + (if i = j ∧ j = k then 1/3 else 0)

theorem grid_sym (i j k : ℕ) : gridWedge i j k = gridWedge j i k := by
  unfold gridWedge
  congr 1
  · ring
  · have h : (i = j ∧ j = k) ↔ (j = i ∧ i = k) := by
      constructor <;> (intro h; exact ⟨h.1.symm, h.1.trans h.2⟩)
    simp [h]

theorem grid_cyc (i j k : ℕ) :
    gridWedge i j k + gridWedge i k j + gridWedge j k i = 1 := by
  rcases lt_trichotomy i j with hij | hij | hij <;>
    rcases lt_trichotomy j k with hjk | hjk | hjk <;>
    rcases lt_trichotomy i k with hik | hik | hik <;>
    first | omega | (simp (disch := omega) only [gridWedge, gridSign, if_pos, if_neg]; norm_num)

/-- Finite grid theorem, proved from the exact wedge tensor (no assumed
cyclic identity). -/
theorem checkerboard_gram_sharp (m : ℕ) (w : Fin m → ℝ)
    (hw : ∑ x, w x = 1) (v : A → Fin m → ℝ)
    (hv : ∀ a, ∑ x, v a x = 0) :
    tensorContraction (fun i j k : Fin m => gridWedge i.val j.val k.val) (features w v) ≥
      1/9 + (3/2) * ∑ a : A, ∑ b : A,
        (moment (fun i j k : Fin m => gridWedge i.val j.val k.val) (v a) (v b) w)^2 := by
  apply finite_gram_sharp
  · intro x y z; exact grid_cyc x.val y.val z.val
  · intro x y z; exact grid_sym x.val y.val z.val
  · exact hw
  · exact hv

#print axioms checkerboard_gram_sharp

/-! Exact primitive Gram relation on a finite ordered grid. Rather than
evaluating the absolute-value kernel and summing it, use the fact that the
grid sign's pairing with a centered feature equals minus twice its prefix
sum minus its mass. This gives the exact integral of linearly interpolated
primitives on every cell. -/

def massPrefix {m : ℕ} (a : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i : Fin m, if i.val < k.val then a i else 0

/-- Pairing of a centered mass feature against the sign on the grid. -/
lemma sign_pairing {m : ℕ} (a : Fin m → ℝ) (ha : ∑ i, a i = 0) (k : Fin m) :
    (∑ i : Fin m, gridSign i.val k.val * a i) = -2 * massPrefix a k - a k := by
  have hpoint (i : Fin m) :
      gridSign i.val k.val * a i =
        a i - 2*(if i.val < k.val then a i else 0) - (if i = k then a i else 0) := by
    rcases lt_trichotomy i.val k.val with h | h | h
    · have hn : i ≠ k := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he)
      simp [gridSign, h, hn]
      ring
    · have he : i = k := Fin.ext h
      subst i
      simp [gridSign]
    · have hn : i ≠ k := fun he => (Nat.ne_of_gt h) (congrArg Fin.val he)
      simp [gridSign, h, Nat.not_lt_of_ge (Nat.le_of_lt h), hn]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
  simp [massPrefix]

/-- Reorder a nested moment to pair the two leaves at each fixed center. -/
lemma moment_center_first (F : X → X → X → ℝ) (a b c : X → ℝ) :
    moment F a b c = ∑ z, (∑ x, ∑ y, F x y z * a x * b y) * c z := by
  unfold moment
  calc
    _ = ∑ x : X, ∑ z : X, ∑ y : X, F x y z * a x * b y * c z := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    _ = ∑ z : X, ∑ x : X, ∑ y : X, F x y z * a x * b y * c z := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

lemma grid_point_mul {m : ℕ} (a b : Fin m → ℝ) (i j k : Fin m) :
    gridWedge i.val j.val k.val * a i * b j =
      (gridSign i.val k.val * a i) * (gridSign j.val k.val * b j) +
        (if i = k ∧ j = k then (1/3)*a k*b k else 0) := by
  have he : (i.val = j.val ∧ j.val = k.val) ↔ i = k ∧ j = k := by
    constructor
    · intro h; exact ⟨Fin.ext (h.1.trans h.2), Fin.ext h.2⟩
    · rintro ⟨hi,hj⟩; subst i; subst j; simp
  by_cases h : i = k ∧ j = k
  · rcases h with ⟨hi,hj⟩; subst i; subst j
    simp [gridWedge, gridSign]
  · have hn : ¬ (i.val = j.val ∧ j.val = k.val) := fun hval => h (he.mp hval)
    simp only [gridWedge, if_neg hn, if_neg h, add_zero]
    ring

lemma grid_center_contraction {m : ℕ} (a b : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, ∑ j : Fin m, gridWedge i.val j.val k.val * a i * b j) =
      (∑ i : Fin m, gridSign i.val k.val * a i) *
      (∑ j : Fin m, gridSign j.val k.val * b j) + (1/3)*a k*b k := by
  simp_rw [grid_point_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  · calc
      _ = ∑ i : Fin m, if i = k then (1/3)*a k*b k else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hi : i = k <;> simp [hi]
      _ = _ := by simp

/-- Exact within-cell integral of the two linear primitives. The mass features
a,b specify the increments; the cell width w specifies the interval length.
The formula follows by integrating (massPrefix a + s*a)*(massPrefix b + s*b)
for s in [0,1]. -/
def primitiveGram {m : ℕ} (w a b : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, w k *
    (massPrefix a k * massPrefix b k + (massPrefix a k * b k + a k * massPrefix b k)/2 + a k*b k/3)

theorem primitive_pair_identity {m : ℕ} (w a b : Fin m → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    moment (fun i j k : Fin m => gridWedge i.val j.val k.val) a b w =
      4*primitiveGram w a b := by
  rw [moment_center_first]
  simp_rw [grid_center_contraction, sign_pairing a ha, sign_pairing b hb]
  unfold primitiveGram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  ring

/-- Integrated squared discrepancy of a checkerboard Gram copula. If its
centered features are v_a, the discrepancy kernel is the sum of H_a(x)H_a(y);
integrating its square gives exactly the squared primitive Gram norm. -/
def discrepancySqGrid {m : ℕ} (w : Fin m → ℝ) (v : A → Fin m → ℝ) : ℝ :=
  ∑ a : A, ∑ b : A, (primitiveGram w (v a) (v b))^2

/-- Sharp finite checkerboard theorem, with the primitive discrepancy explicitly
computed from the finite mass features rather than assumed as a hypothesis.
This is the algebraic signed-wedge form of the target 18-inequality. -/
theorem checkerboard_quantitative (m : ℕ) (w : Fin m → ℝ)
    (hw : ∑ x, w x = 1) (v : A → Fin m → ℝ) (hv : ∀ a, ∑ x, v a x = 0) :
    (1+3*tensorContraction (fun i j k : Fin m => gridWedge i.val j.val k.val)
      (features w v))/4 ≥ 1/3+18*discrepancySqGrid w v := by
  have h := checkerboard_gram_sharp m w hw v hv
  simp_rw [primitive_pair_identity w _ _ (hv _) (hv _)] at h
  have heq : (∑ a : A, ∑ b : A, (4*primitiveGram w (v a) (v b))^2) =
      16*discrepancySqGrid w v := by
    unfold discrepancySqGrid
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [heq] at h
  linarith

#print axioms primitive_pair_identity
#print axioms checkerboard_quantitative


open MeasureTheory
open scoped Interval

/-- Actual interval integration of the product of two affine primitives. -/
lemma cell_integral (p q r s : ℝ) :
    (∫ t in (0 : ℝ)..1, (p+t*q)*(r+t*s)) =
      p*r + (p*s+q*r)/2 + q*s/3 := by
  have heq : (fun t : ℝ => (p+t*q)*(r+t*s)) =
      (fun t => p*r + (p*s+q*r)*t + (q*s)*t^2) := by ext t; ring
  rw [heq]
  have h0 : IntervalIntegrable (fun _ : ℝ => p*r) volume 0 1 :=
    Continuous.intervalIntegrable continuous_const _ _
  have h1 : IntervalIntegrable (fun t : ℝ => (p*s+q*r)*t) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : IntervalIntegrable (fun t : ℝ => (q*s)*t^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1]
  rw [intervalIntegral.integral_const_mul (p*s+q*r) (fun t : ℝ => t),
    intervalIntegral.integral_const_mul (q*s) (fun t : ℝ => t^2),
    intervalIntegral.integral_const, integral_id, integral_pow]
  simp only [smul_eq_mul, sub_zero]
  norm_num
  ring

def cellPrimitive {m : ℕ} (a : Fin m → ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  massPrefix a i + t * a i

/-- Integral interpretation of primitiveGram on the disjoint union of
unit cells with masses w (equivalently, a partition of an interval into
cells of widths w). -/
theorem primitiveGram_integral {m : ℕ} (w a b : Fin m → ℝ) :
    primitiveGram w a b =
      ∑ i : Fin m, w i * (∫ t in (0 : ℝ)..1, cellPrimitive a i t * cellPrimitive b i t) := by
  unfold primitiveGram cellPrimitive
  simp_rw [cell_integral]

/-- Factorization of a finite PSD centered matrix into centered Gram features.
The condition on all row sums is a consequence of uniform marginals after
subtracting the independent mass matrix. -/
theorem psd_centered_gram {Q : Matrix X X ℝ} (hQ : Q.PosSemidef)
    (hcenter : ∀ i, ∑ j, Q i j = 0) :
    ∃ v : X → X → ℝ, (∀ a, ∑ i, v a i = 0) ∧
      ∀ i j, Q i j = ∑ a, v a i * v a j := by
  classical
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hQ
  have hentry (i j : X) : Q i j = ∑ a : X, B a i * B a j := by
    rw [hB, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial]
  have hsum : (∑ a : X, (∑ i : X, B a i)^2) = 0 := by
    calc
      _ = ∑ a : X, ∑ i : X, ∑ j : X, B a i * B a j := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
      _ = ∑ i : X, ∑ a : X, ∑ j : X, B a i * B a j := Finset.sum_comm
      _ = ∑ i : X, ∑ j : X, ∑ a : X, B a i * B a j := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
      _ = ∑ i : X, ∑ j : X, Q i j := by simp_rw [← hentry]
      _ = 0 := by simp [hcenter]
  refine ⟨B, ?_, hentry⟩
  intro a
  have hle : (∑ i : X, B a i)^2 ≤ (∑ b : X, (∑ i : X, B b i)^2) := by
    apply Finset.single_le_sum (f := fun b : X => (∑ i : X, B b i)^2)
    · intro b _; exact sq_nonneg _
    · exact Finset.mem_univ a
  rw [hsum] at hle
  have hz : (∑ i : X, B a i)^2 = 0 := le_antisymm hle (sq_nonneg _)
  exact (pow_eq_zero hz)

#print axioms psd_centered_gram
#print axioms primitiveGram_integral



/-- Grid statistic defined directly from cell masses, without Gram features. -/
def massTensorContraction {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ x : Fin m × Fin m × Fin m, ∑ y : Fin m × Fin m × Fin m,
    gridWedge x.1.val x.2.1.val x.2.2.val *
    gridWedge y.1.val y.2.1.val y.2.2.val *
      (P x.1 y.1 * P x.2.1 y.2.1 * P x.2.2 y.2.2)

/-- A cell-local bilinear CDF discrepancy, represented by its mass matrix entries. -/
def stepWeight {m : ℕ} (i k : Fin m) (s : ℝ) : ℝ :=
  (if k.val < i.val then 1 else 0) + (if k=i then s else 0)

def cdfCell {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (s t : ℝ) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin m, Q k l * stepWeight i k s * stepWeight j l t

lemma step_pairing {m : ℕ} (a : Fin m → ℝ) (i : Fin m) (s : ℝ) :
    ∑ k : Fin m, a k * stepWeight i k s = cellPrimitive a i s := by
  classical
  unfold stepWeight cellPrimitive massPrefix
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp
  ring

lemma cdfCell_gram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (v : A → Fin m → ℝ) (hQ : ∀ k l, Q k l = ∑ a, v a k * v a l)
    (i j : Fin m) (s t : ℝ) :
    cdfCell Q i j s t = ∑ a : A, cellPrimitive (v a) i s * cellPrimitive (v a) j t := by
  unfold cdfCell
  simp_rw [hQ, ← step_pairing, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ k : Fin m, ∑ a : A, ∑ l : Fin m,
      v a k * v a l * stepWeight i k s * stepWeight j l t := by
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ k : Fin m, ∑ l : Fin m,
      v a k * v a l * stepWeight i k s * stepWeight j l t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      ring

/-- Exact squared integral of the cellwise CDF discrepancy on the unit-square
cells rescaled by the marginal widths. -/
def cdfCellL2Sq {m : ℕ} (w : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, w i * w j *
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (cdfCell Q i j s t)^2)


lemma integral_sq_cell_gram {m : ℕ} (v : A → Fin m → ℝ) (i j : Fin m) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (∑ a : A, cellPrimitive (v a) i s * cellPrimitive (v a) j t)^2) =
    ∑ a : A, ∑ b : A,
      (∫ s in (0 : ℝ)..1, cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
      (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t) := by
  have hinner (s : ℝ) :
      (∫ t in (0 : ℝ)..1,
      (∑ a : A, cellPrimitive (v a) i s * cellPrimitive (v a) j t)^2) =
      ∑ a : A, ∑ b : A, (cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
      (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t) := by
    have heq : (fun t : ℝ =>
        (∑ a : A, cellPrimitive (v a) i s * cellPrimitive (v a) j t)^2) =
        (fun t => ∑ a : A, ∑ b : A,
          (cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
          (cellPrimitive (v a) j t * cellPrimitive (v b) j t)) := by
      ext t
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [heq, intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl; intro a _
      rw [intervalIntegral.integral_finset_sum]
      · apply Finset.sum_congr rfl; intro b _
        rw [intervalIntegral.integral_const_mul]
      · intro b _
        apply Continuous.intervalIntegrable
        unfold cellPrimitive
        fun_prop
    · intro a _
      apply Continuous.intervalIntegrable
      unfold cellPrimitive
      fun_prop
  simp_rw [hinner]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl; intro a _
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl; intro b _
      rw [intervalIntegral.integral_mul_const]
    · intro b _
      apply Continuous.intervalIntegrable
      unfold cellPrimitive
      fun_prop
  · intro a _
    apply Continuous.intervalIntegrable
    unfold cellPrimitive
    fun_prop

theorem cdfCellL2Sq_gram {m : ℕ} (w : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (v : A → Fin m → ℝ) (hQ : ∀ k l, Q k l = ∑ a, v a k * v a l) :
    cdfCellL2Sq w Q = discrepancySqGrid w v := by
  unfold cdfCellL2Sq
  simp_rw [cdfCell_gram Q v hQ]
  simp_rw [integral_sq_cell_gram]
  simp only [discrepancySqGrid, primitiveGram_integral, pow_two]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i : Fin m, ∑ a : A, ∑ j : Fin m, ∑ b : A, w i * w j *
        ((∫ s in (0 : ℝ)..1, cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
         (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t)) := by
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ i : Fin m, ∑ j : Fin m, ∑ b : A, w i * w j *
        ((∫ s in (0 : ℝ)..1, cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
         (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t)) := Finset.sum_comm
    _ = ∑ a : A, ∑ i : Fin m, ∑ b : A, ∑ j : Fin m, w i * w j *
        ((∫ s in (0 : ℝ)..1, cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
         (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t)) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ b : A, ∑ i : Fin m, ∑ j : Fin m, w i * w j *
        ((∫ s in (0 : ℝ)..1, cellPrimitive (v a) i s * cellPrimitive (v b) i s) *
         (∫ t in (0 : ℝ)..1, cellPrimitive (v a) j t * cellPrimitive (v b) j t)) := by
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring

theorem checkerboard_psd_cdf {m : ℕ} (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hcenter : ∀ i, ∑ j, Q i j = 0) :
    (1+3*massTensorContraction (fun i j => w i*w j+Q i j))/4 ≥
      1/3+18*cdfCellL2Sq w Q := by
  obtain ⟨v,hv,hentry⟩ := psd_centered_gram hQ hcenter
  rw [cdfCellL2Sq_gram w Q v hentry]
  have hgram (i j : Fin m) : gram (features w v) i j = w i*w j+Q i j := by
    simp [gram, Fintype.sum_option, features, hentry]
  have hstat : massTensorContraction (fun i j => w i*w j+Q i j) =
      tensorContraction (fun i j k : Fin m => gridWedge i.val j.val k.val) (features w v) := by
    simp only [massTensorContraction, tensorContraction, hgram]
  rw [hstat]
  exact checkerboard_quantitative m w hw v hv

#print axioms cdfCellL2Sq_gram
#print axioms checkerboard_psd_cdf

/-! Independent exact-rational polynomial certificates. Each integral is
implemented from monomial integration, not from precomputed moment values.
A separated bivariate polynomial is a finite sum c p(x) q(y). -/

namespace Exact

abbrev Poly := List (ℚ × ℕ)
def const (a : ℚ) : Poly := [(a, 0)]
def add (p q : Poly) : Poly := p ++ q
def scale (a : ℚ) (p : Poly) : Poly := p.map fun (c,k) => (a*c,k)
def mul (p q : Poly) : Poly :=
  p.flatMap fun (a,i) => q.map fun (b,j) => (a*b,i+j)
def primitive (p : Poly) : Poly :=
  p.map fun (c,k) => (c/(k+1),k+1)
def integrate (p : Poly) : ℚ := (p.map fun (c,k) => c/(k+1)).sum

abbrev SepPoly := List (ℚ × Poly × Poly)
def sepMul (p q : SepPoly) : SepPoly :=
  p.flatMap fun (a,p₁,p₂) => q.map fun (b,q₁,q₂) => (a*b,mul p₁ q₁,mul p₂ q₂)
def sepIntegrate (p : SepPoly) : ℚ :=
  (p.map fun (a,p₁,p₂) => a*integrate p₁*integrate p₂).sum

def L2 : Poly := [(1,0),(-6,1),(6,2)]
def L4 : Poly := [(1,0),(-20,1),(90,2),(-140,3),(70,4)]
def m : Poly := [(-1,0),(2,1)]

/-- Exact signed-wedge integral of the rank-one polynomial density
1+λh(x)h(y), computed by distributing and integrating
ρ(x,y)[(2x−1)(2y−1)+4λH(x)H(y)]². -/
def wedgeIntegral (h : Poly) (lam : ℚ) : ℚ :=
  let H := primitive h
  let density : SepPoly := [(1,const 1,const 1),(lam,h,h)]
  let signedMean : SepPoly := [(1,m,m),(4*lam,H,H)]
  sepIntegrate (sepMul density (sepMul signedMean signedMean))

/-- The exact squared integral of the rank-one copula discrepancy λH(x)H(y). -/
def discrepancySq (h : Poly) (lam : ℚ) : ℚ :=
  let H := primitive h
  sepIntegrate (sepMul [(lam,H,H)] [(lam,H,H)])

def hNeg : Poly := add L4 (scale (1/1000) L2)
def Aneg : ℚ := integrate (mul (primitive hNeg) (primitive hNeg))
def Mneg : ℚ := integrate (mul m (primitive hNeg))
def lambdaNeg : ℚ := -(Mneg^2)/(Aneg^2)

theorem L2_centered : integrate L2 = 0 := by decide +kernel
theorem L4_centered : integrate L4 = 0 := by decide +kernel
theorem hNeg_centered : integrate hNeg = 0 := by decide +kernel
theorem Aneg_exact : Aneg = 79191/110000000 := by decide +kernel
theorem Mneg_exact : Mneg = -1/30000 := by decide +kernel
theorem lambdaNeg_exact : lambdaNeg = -121000000/56440930329 := by decide +kernel
theorem lambdaNeg_negative : lambdaNeg < 0 := by decide +kernel
theorem lambdaNeg_small : -lambdaNeg * (1001/1000)^2 < 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem nsd_wedge_exact : wedgeIntegral hNeg lambdaNeg = 1/9 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem l4_sharp_equality :
    (1+3*wedgeIntegral L4 (1/2))/4 - 1/3 = 18 * discrepancySq L4 (1/2) := by decide +kernel

theorem l4_nonuniform_discrepancy : 0 < discrepancySq L4 (1/2) := by decide +kernel

def l2real (x : ℝ) : ℝ := 6*x^2-6*x+1
def l4real (x : ℝ) : ℝ := 70*x^4-140*x^3+90*x^2-20*x+1

lemma l2_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |l2real x| ≤ 1 := by
  rw [abs_le]
  unfold l2real
  constructor <;> nlinarith [sq_nonneg (x-1/2), mul_nonneg hx0 (sub_nonneg.mpr hx1)]

lemma l4_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |l4real x| ≤ 1 := by
  let t := (2*x-1)^2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have heq : l4real x = (35*t^2-30*t+3)/8 := by unfold l4real; dsimp [t]; ring
  rw [heq, abs_le]
  constructor
  · nlinarith [sq_nonneg (t-3/7)]
  · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]

lemma hNeg_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |l4real x + (1/1000)*l2real x| ≤ 1001/1000 := by
  calc
    _ ≤ |l4real x| + |(1/1000 : ℝ)*l2real x| := abs_add_le _ _
    _ ≤ 1001/1000 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/1000 : ℝ))]
      linarith [l4_bound x hx0 hx1, l2_bound x hx0 hx1]

/-- Strict positivity of the explicit non-PSD counterexample on the square. -/
theorem nsd_density_positive (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < 1 + (-121000000/56440930329 : ℝ) *
      (l4real x + (1/1000)*l2real x) * (l4real y + (1/1000)*l2real y) := by
  let a := l4real x + (1/1000)*l2real x
  let b := l4real y + (1/1000)*l2real y
  have ha : |a| ≤ 1001/1000 := hNeg_bound x hx0 hx1
  have hb : |b| ≤ 1001/1000 := hNeg_bound y hy0 hy1
  have hprod : a*b ≤ (1001/1000 : ℝ)^2 := by
    calc
      _ ≤ |a*b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ (1001/1000 : ℝ)*(1001/1000) :=
        mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  change 0 < 1 + (-121000000/56440930329 : ℝ)*a*b
  nlinarith

#print axioms nsd_wedge_exact
#print axioms l4_sharp_equality
#print axioms nsd_density_positive

end Exact

end
end PSDWedge

