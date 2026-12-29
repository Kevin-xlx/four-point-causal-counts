import PSDWedge

open MeasureTheory
open scoped Interval
namespace VoyagerSharpness
open PSDWedge.Exact
noncomputable section

/-- Interpret the rational list-polynomial certificate over the real numbers. -/
def peval : Poly → ℝ → ℝ
  | [], _ => 0
  | (c,k)::p,x => (c:ℝ)*x^k+peval p x

lemma peval_append (p q : Poly) (x : ℝ) :
    peval (p++q) x=peval p x+peval q x := by
  induction p with
  | nil => simp [peval]
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    simp [peval,ih,add_assoc]

lemma peval_const (c : ℚ) (x : ℝ) : peval (const c) x=c := by simp [const,peval]

lemma peval_mulTerm (a : ℚ) (i : ℕ) (q : Poly) (x : ℝ) :
    peval (q.map fun (b,j) => (a*b,i+j)) x=(a:ℝ)*x^i*peval q x := by
  induction q with
  | nil => simp [peval]
  | cons t q ih =>
    rcases t with ⟨b,j⟩
    simp only [List.map_cons,peval,Rat.cast_mul,pow_add,ih]
    ring

lemma peval_mul (p q : Poly) (x : ℝ) :
    peval (mul p q) x=peval p x*peval q x := by
  induction p with
  | nil => simp [mul,peval]
  | cons t p ih =>
    rcases t with ⟨a,i⟩
    simp only [mul,List.flatMap_cons,peval_append,peval,peval_mulTerm]
    unfold mul at ih
    rw [ih]
    ring

lemma peval_continuous (p : Poly) : Continuous (peval p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    rcases t with ⟨a,k⟩
    exact (continuous_const.mul (continuous_id.pow k)).add ih

/-- Exact termwise integration is not assumed: this proves it over arbitrary
real upper endpoints by induction on the certificate polynomial. -/
theorem peval_primitive_integral (p : Poly) (x : ℝ) :
    (∫ z in (0:ℝ)..x, peval p z)=peval (primitive p) x := by
  induction p with
  | nil => simp [peval,primitive]
  | cons t p ih =>
    rcases t with ⟨c,k⟩
    simp only [peval,primitive,List.map_cons]
    have hc : Continuous (fun z : ℝ => (c:ℝ)*z^k) := continuous_const.mul (continuous_id.pow _)
    rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 x)
      ((peval_continuous p).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      integral_pow,ih]
    simp only [primitive]
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast, Rat.cast_one,zero_pow (Nat.succ_ne_zero k),sub_zero]
    ring

lemma peval_primitive_one (p : Poly) : peval (primitive p) 1=(integrate p:ℝ) := by
  induction p with
  | nil => simp [primitive,integrate,peval]
  | cons t p ih =>
    rcases t with ⟨c,k⟩
    simp only [primitive,List.map_cons,peval,one_pow,mul_one,integrate,List.sum_cons,Rat.cast_add]
    unfold primitive integrate at ih
    exact congrArg (fun z : ℝ => ((c/(k+1):ℚ):ℝ)+z) ih

theorem peval_integral (p : Poly) :
    (∫ z in (0:ℝ)..1, peval p z)=(integrate p:ℝ) :=
  (peval_primitive_integral p 1).trans (peval_primitive_one p)

/-- Interpret the separable bivariate list-polynomial certificate. -/
def seval : SepPoly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (a,p,q)::r,x,y => (a:ℝ)*peval p x*peval q y+seval r x y

lemma seval_append (p q : SepPoly) (x y : ℝ) :
    seval (p++q) x y=seval p x y+seval q x y := by
  induction p with
  | nil => simp [seval]
  | cons t p ih =>
    rcases t with ⟨a,b,c⟩
    simp [seval,ih,add_assoc]

lemma seval_mulTerm (a : ℚ) (p q : Poly) (r : SepPoly) (x y : ℝ) :
    seval (r.map fun (b,p',q') => (a*b,mul p p',mul q q')) x y =
      (a:ℝ)*peval p x*peval q y*seval r x y := by
  induction r with
  | nil => simp [seval]
  | cons t r ih =>
    rcases t with ⟨b,p',q'⟩
    simp only [List.map_cons,seval,Rat.cast_mul,peval_mul,ih]
    ring

lemma seval_mul (p q : SepPoly) (x y : ℝ) :
    seval (sepMul p q) x y=seval p x y*seval q x y := by
  induction p with
  | nil => simp [sepMul,seval]
  | cons t p ih =>
    rcases t with ⟨a,r,s⟩
    simp only [sepMul,List.flatMap_cons,seval_append,seval,seval_mulTerm]
    unfold sepMul at ih
    rw [ih]
    ring

lemma seval_continuous_y (p : SepPoly) (x : ℝ) : Continuous (fun y => seval p x y) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    rcases t with ⟨a,r,s⟩
    exact (continuous_const.mul (peval_continuous s)).add ih

def yIntegrated : SepPoly → ℝ → ℝ
  | [],_ => 0
  | (a,p,q)::r,x => (a:ℝ)*peval p x*(integrate q:ℝ)+yIntegrated r x

lemma yIntegrated_continuous (p : SepPoly) : Continuous (yIntegrated p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    rcases t with ⟨a,r,s⟩
    exact ((continuous_const.mul (peval_continuous r)).mul continuous_const).add ih

lemma seval_inner_integral (p : SepPoly) (x : ℝ) :
    (∫ y in (0:ℝ)..1,seval p x y)=yIntegrated p x := by
  induction p with
  | nil => simp [seval,yIntegrated]
  | cons t p ih =>
    rcases t with ⟨a,r,s⟩
    simp only [seval,yIntegrated]
    rw [intervalIntegral.integral_add ((continuous_const.mul (peval_continuous s)).intervalIntegrable _ _)
        ((seval_continuous_y p x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,peval_integral,ih]

lemma yIntegrated_integral (p : SepPoly) :
    (∫ x in (0:ℝ)..1,yIntegrated p x)=(sepIntegrate p:ℝ) := by
  induction p with
  | nil => simp [yIntegrated,sepIntegrate]
  | cons t p ih =>
    rcases t with ⟨a,r,s⟩
    simp only [yIntegrated]
    rw [intervalIntegral.integral_add (((continuous_const.mul (peval_continuous r)).mul continuous_const).intervalIntegrable _ _)
        ((yIntegrated_continuous p).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,peval_integral,ih]
    simp only [sepIntegrate,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul]

/-- Kernel-checked semantic correctness of the rational 2D polynomial integrator. -/
theorem sepIntegrate_real (p : SepPoly) :
    (∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,seval p x y)=(sepIntegrate p:ℝ) := by
  simp_rw [seval_inner_integral]
  exact yIntegrated_integral p

def realWedge (h : Poly) (lam : ℚ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    (1+(lam:ℝ)*peval h x*peval h y) *
      (peval m x*peval m y+4*(lam:ℝ)*peval (primitive h) x*peval (primitive h) y)^2

def realDiscrepancySq (h : Poly) (lam : ℚ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    ((lam:ℝ)*peval (primitive h) x*peval (primitive h) y)^2

theorem wedge_integrator_correct (h : Poly) (lam : ℚ) :
    realWedge h lam = (wedgeIntegral h lam:ℝ) := by
  unfold wedgeIntegral
  rw [← sepIntegrate_real]
  unfold realWedge
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  rw [seval_mul,seval_mul]
  simp only [seval,peval_const,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  ring

theorem discrepancy_integrator_correct (h : Poly) (lam : ℚ) :
    realDiscrepancySq h lam = (discrepancySq h lam:ℝ) := by
  unfold discrepancySq
  rw [← sepIntegrate_real]
  unfold realDiscrepancySq
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  rw [seval_mul]
  simp only [seval]
  ring

theorem sharp_real_equality :
    (1+3*realWedge L4 (1/2))/4 - 1/3 = 18 * realDiscrepancySq L4 (1/2) := by
  rw [wedge_integrator_correct,discrepancy_integrator_correct]
  have hh := congrArg (fun q : ℚ => (q:ℝ)) l4_sharp_equality
  push_cast at hh
  exact hh

theorem sharp_real_discrepancy_pos : 0 < realDiscrepancySq L4 (1/2) := by
  rw [discrepancy_integrator_correct]
  exact_mod_cast l4_nonuniform_discrepancy

theorem nsd_real_wedge_exact : realWedge hNeg lambdaNeg=1/9 := by
  rw [wedge_integrator_correct]
  have hh := congrArg (fun q : ℚ => (q:ℝ)) nsd_wedge_exact
  push_cast at hh
  exact hh

#print axioms sepIntegrate_real
#print axioms sharp_real_equality
#print axioms sharp_real_discrepancy_pos
#print axioms nsd_real_wedge_exact

end
end VoyagerSharpness
