import GridMixed
import GridProfiles
import FourPointPSD
open MeasureTheory Filter Topology
open scoped BigOperators Interval
namespace SignedFour.Bridge
open PSDWedge FourPointNSDGrid VoyagerCheckerboard
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {m : ℕ}

open FourPointProduct FourPointCertificate

theorem grid_actual (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y) :
    GridTargets μ X Y := by
  obtain ⟨hg,hp⟩ := actual_profiles hx hy hs hn
  exact ⟨hg,hp,actual_mixed hx hy hs hn⟩

theorem nsd_four_iid_stability (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y) (hn : CopulaNegativeCovariance μ X Y) :
    9*E μ X Y ≤ fourTV (fourLawNested μ X Y) := by
  rw [fourLawNested_eq μ X Y]
  exact nsd_conditional hx hy hs hn (grid_actual hx hy hs hn)

theorem signed_four_iid_stability (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y)
    (sign : CopulaPositive μ X Y ∨ CopulaNegativeCovariance μ X Y) :
    9*E μ X Y ≤ fourTV (fourLawNested μ X Y) := by
  rcases sign with hp | hn
  · have h : 16*E μ X Y ≤ fourTV (fourLawNested μ X Y) :=
      psd_four_iid_stability μ X Y hx.meas hy.meas hx.mem hy.mem hx.law hy.law hs hp
    have d : 0 ≤ fourTV (fourLawNested μ X Y) := by unfold fourTV; positivity
    linarith only [h,d]
  · exact nsd_four_iid_stability hx hy hs hn

open VoyagerIID VoyagerRankWedge in
theorem signed_four_rank_stability (hx : Axis μ X) (hy : Axis μ Y)
    (hs : CopulaSymmetric μ X Y)
    (sign : CopulaPositive μ X Y ∨ CopulaNegativeCovariance μ X Y) :
    9*E μ X Y ≤ fourTV (fun k : Fin 7 =>
      (μ.prod (iid3 μ)).real {z | inversionCount4 (fun i => X ((nest4 Ω).symm z i))
        (fun i => Y ((nest4 Ω).symm z i))=k.val}) := by
  have eq := funext (fourLaw_actual_ranks μ X Y hx.mem hy.mem hx.law hy.law)
  rw [← eq]
  exact signed_four_iid_stability hx hy hs sign

#print axioms grid_actual
#print axioms nsd_four_iid_stability
#print axioms signed_four_iid_stability
#print axioms signed_four_rank_stability
end
end SignedFour.Bridge
