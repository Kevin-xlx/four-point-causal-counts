import FourPointProduct
import FourPointScalar

open MeasureTheory
open scoped BigOperators
namespace FourPointProduct
noncomputable section

def edges3 : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
def edges4 : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def edgeBy {Ω : Type*} {N M : ℕ} (D : Ω×Ω→ℝ) (es : Fin M → Fin N × Fin N)
    (k : Fin M) : (Fin N→Ω)→ℝ := edge D (es k).1 (es k).2

def sumEdges {Ω : Type*} {N M : ℕ} (D : Ω×Ω→ℝ) (es : Fin M → Fin N × Fin N)
    (ω : Fin N→Ω) : ℝ := ∑ k, edgeBy D es k ω

def shared {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  a.1=b.1 ∨ a.1=b.2 ∨ a.2=b.1 ∨ a.2=b.2

instance {n : ℕ} (a b : Fin n × Fin n) : Decidable (shared a b) := by unfold shared; infer_instance

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (D : Ω×Ω→ℝ)
variable (hm : Measurable D) (hb : ∀ z, |D z|≤1)
variable (hs : ∀ x y, D (x,y)=D (y,x)) (hi : ∀ z, D z * D z=D z)

include hs in
lemma edge_flip {n : ℕ} (i j : Fin n) (ω : Fin n→Ω) :
    edge D i j ω=edge D j i ω := hs _ _

include hm hi in
lemma diag3 (i j : Fin 3) (hij : i≠j) :
    (∫ ω,edge D i j ω * edge D i j ω ∂iid μ 3)=meanEdge μ D := by
  calc
    _ = ∫ ω,edge D i j ω ∂iid μ 3 := integral_congr_ae (Filter.Eventually.of_forall (fun ω => hi _))
    _ = _ := iid3_mean_distinct μ D hm i j hij

include hm hi in
lemma diag4 (i j : Fin 4) (hij : i≠j) :
    (∫ ω,edge D i j ω * edge D i j ω ∂iid μ 4)=meanEdge μ D := by
  calc
    _ = ∫ ω,edge D i j ω ∂iid μ 4 := integral_congr_ae (Filter.Eventually.of_forall (fun ω => hi _))
    _ = _ := iid4_mean_distinct μ D hm i j hij

include hs in
lemma overlap3_10 (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D j i ω * edge D i k ω ∂iid μ 3)=overlap μ D := by
  simpa only [edge_flip D hs j i] using iid3_overlap_distinct μ D i j k hij hik hjk

include hs in
lemma overlap3_11 (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D j i ω * edge D k i ω ∂iid μ 3)=overlap μ D := by
  rw [show (fun ω => edge D j i ω * edge D k i ω) = fun ω => edge D i j ω*edge D i k ω by
    funext ω; rw [edge_flip D hs j i,edge_flip D hs k i]]
  exact iid3_overlap_distinct μ D i j k hij hik hjk

include hs in
lemma overlap3_01 (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D i j ω * edge D k i ω ∂iid μ 3)=overlap μ D := by
  rw [show (fun ω => edge D i j ω * edge D k i ω) = fun ω => edge D i j ω*edge D i k ω by
    funext ω; rw [edge_flip D hs k i]]
  exact iid3_overlap_distinct μ D i j k hij hik hjk

include hm hs in
lemma overlap4_10 (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D j i ω * edge D i k ω ∂iid μ 4)=overlap μ D := by
  rw [show (fun ω => edge D j i ω * edge D i k ω) = fun ω => edge D i j ω*edge D i k ω by
    funext ω; rw [edge_flip D hs j i]]
  exact iid4_overlap_distinct μ D hm i j k hij hik hjk

include hm hs in
lemma overlap4_11 (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D j i ω * edge D k i ω ∂iid μ 4)=overlap μ D := by
  rw [show (fun ω => edge D j i ω * edge D k i ω) = fun ω => edge D i j ω*edge D i k ω by
    funext ω; rw [edge_flip D hs j i,edge_flip D hs k i]]
  exact iid4_overlap_distinct μ D hm i j k hij hik hjk

include hm hs in
lemma overlap4_01 (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ ω,edge D i j ω * edge D k i ω ∂iid μ 4)=overlap μ D := by
  rw [show (fun ω => edge D i j ω * edge D k i ω) = fun ω => edge D i j ω*edge D i k ω by
    funext ω; rw [edge_flip D hs k i]]
  exact iid4_overlap_distinct μ D hm i j k hij hik hjk

include hm hs hi in
theorem edge3_pair (a b : Fin 3) :
    (∫ ω,edgeBy D edges3 a ω * edgeBy D edges3 b ω ∂iid μ 3) =
    if a=b then meanEdge μ D else overlap μ D := by
  fin_cases a <;> fin_cases b <;> norm_num [edgeBy,edges3]
  all_goals first
    | (apply diag3 μ D hm hi <;> decide)
    | (apply iid3_overlap_distinct μ D <;> decide)
    | (apply overlap3_10 μ D hs <;> decide)
    | (apply overlap3_11 μ D hs <;> decide)
    | (apply overlap3_01 μ D hs <;> decide)

include hm hs hi in
theorem edge4_pair (a b : Fin 6) :
    (∫ ω,edgeBy D edges4 a ω * edgeBy D edges4 b ω ∂iid μ 4) =
    if a=b then meanEdge μ D else if shared (edges4 a) (edges4 b) then overlap μ D else (meanEdge μ D)^2 := by
  fin_cases a <;> fin_cases b <;> norm_num [edgeBy,edges4,shared]
  all_goals first
    | (apply diag4 μ D hm hi <;> decide)
    | (apply iid4_overlap_distinct μ D hm <;> decide)
    | (apply overlap4_10 μ D hm hs <;> decide)
    | (apply overlap4_11 μ D hm hs <;> decide)
    | (apply overlap4_01 μ D hm hs <;> decide)
    | (apply iid4_disjoint_distinct μ D <;> decide)

include hm hb in
lemma sumEdges_integrable {N M : ℕ} (es : Fin M → Fin N × Fin N) :
    Integrable (sumEdges D es) (iid μ N) :=
  integrable_finset_sum _ (fun k _ => edge_integrable μ D hm hb (es k).1 (es k).2)

include hm hb in
lemma sumEdges_square_integral {N M : ℕ} (es : Fin M → Fin N × Fin N) :
    (∫ ω,(sumEdges D es ω)^2 ∂iid μ N) =
    ∑ a,∑ b, ∫ ω, edgeBy D es a ω*edgeBy D es b ω ∂iid μ N := by
  have he (ω : Fin N→Ω) : (sumEdges D es ω)^2 = ∑ a,∑ b,
      edgeBy D es a ω*edgeBy D es b ω := by
    unfold sumEdges
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl; intro a _
    rw [integral_finset_sum]
    intro b _
    exact edge_mul_integrable μ D hm hb (es a).1 (es a).2 (es b).1 (es b).2
  · intro a _
    exact integrable_finset_sum _ (fun b _ => edge_mul_integrable μ D hm hb (es a).1 (es a).2 (es b).1 (es b).2)

include hm hb in
lemma sumEdges_squared_integrable {N M : ℕ} (es : Fin M → Fin N × Fin N) :
    Integrable (fun ω => (sumEdges D es ω)^2) (iid μ N) := by
  have he (ω : Fin N→Ω) : (sumEdges D es ω)^2 = ∑ a,∑ b,
      edgeBy D es a ω*edgeBy D es b ω := by
    unfold sumEdges
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he]
  exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _
    (fun b _ => edge_mul_integrable μ D hm hb (es a).1 (es a).2 (es b).1 (es b).2))

include hm hb in
lemma sumEdges3_mean : (∫ ω,sumEdges D edges3 ω ∂iid μ 3)=3*meanEdge μ D := by
  unfold sumEdges
  rw [integral_finset_sum]
  · have he (a : Fin 3) : (∫ ω,edgeBy D edges3 a ω ∂iid μ 3)=meanEdge μ D :=
      iid3_mean_distinct μ D hm _ _ (by fin_cases a <;> decide)
    simp_rw [he]
    simp [nsmul_eq_mul]
  · intro a _
    exact edge_integrable μ D hm hb (edges3 a).1 (edges3 a).2

include hm hb in
lemma sumEdges4_mean : (∫ ω,sumEdges D edges4 ω ∂iid μ 4)=6*meanEdge μ D := by
  unfold sumEdges
  rw [integral_finset_sum]
  · have he (a : Fin 6) : (∫ ω,edgeBy D edges4 a ω ∂iid μ 4)=meanEdge μ D :=
      iid4_mean_distinct μ D hm _ _ (by fin_cases a <;> decide)
    simp_rw [he]
    simp [nsmul_eq_mul]
  · intro a _
    exact edge_integrable μ D hm hb (edges4 a).1 (edges4 a).2

include hm hb hs hi in
theorem sumEdges3_second : (∫ ω,(sumEdges D edges3 ω)^2 ∂iid μ 3) =
    3*meanEdge μ D+6*overlap μ D := by
  rw [sumEdges_square_integral μ D hm hb]
  simp_rw [edge3_pair μ D hm hs hi]
  norm_num [Fin.sum_univ_succ]
  simp (disch := decide) only [if_pos,if_neg]
  ring

include hm hb hs hi in
theorem sumEdges4_second : (∫ ω,(sumEdges D edges4 ω)^2 ∂iid μ 4) =
    6*meanEdge μ D+24*overlap μ D+6*(meanEdge μ D)^2 := by
  rw [sumEdges_square_integral μ D hm hb]
  simp_rw [edge4_pair μ D hm hs hi]
  norm_num [Fin.sum_univ_succ,edges4,shared]
  simp (disch := decide) only [if_pos,if_neg]
  ring

include hm hb in
lemma centered_second {N M : ℕ} (es : Fin M → Fin N × Fin N) (c : ℝ) :
    (∫ ω,(sumEdges D es ω-c)^2 ∂iid μ N) =
      (∫ ω,(sumEdges D es ω)^2 ∂iid μ N)-2*c*(∫ ω,sumEdges D es ω ∂iid μ N)+c^2 := by
  have he (ω : Fin N→Ω) : (sumEdges D es ω-c)^2 =
      (sumEdges D es ω)^2-2*c*sumEdges D es ω+c^2 := by ring
  simp_rw [he]
  rw [integral_add,integral_sub,integral_const_mul,integral_const]
  · simp
  · exact sumEdges_squared_integrable μ D hm hb es
  · exact (sumEdges_integrable μ D hm hb es).const_mul _
  · exact (sumEdges_squared_integrable μ D hm hb es).sub ((sumEdges_integrable μ D hm hb es).const_mul _)
  · exact integrable_const _

/- The full actual iid second-moment identity for any symmetric indicator D.
No exchangeability, independence, or moment identity is postulated. -/
include hm hb hs hi in
theorem actual_iid_moment_identity :
    ((∫ ω,(sumEdges D edges3 ω-3/2)^2 ∂iid μ 3)-1/4)/4-1/6 =
      ((∫ ω,(sumEdges D edges4 ω-3)^2 ∂iid μ 4)-13/6)/16 -
        3*(1-meanEdge μ D*2)^2/32 := by
  rw [centered_second μ D hm hb,centered_second μ D hm hb,
    sumEdges3_second μ D hm hb hs hi,sumEdges4_second μ D hm hb hs hi,
    sumEdges3_mean μ D hm hb,sumEdges4_mean μ D hm hb]
  ring

end
#print axioms actual_iid_moment_identity
end
end FourPointProduct

