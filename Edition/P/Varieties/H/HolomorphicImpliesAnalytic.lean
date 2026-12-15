/- Reading edition
Proves that a function from complex coordinate space into a finite-dimensional complex
normed space that is holomorphic at a point is complex analytic there, working
coordinatewise through a fixed finite basis.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.P.PolydiscCauchyAnalyticity

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties2.OperatorModel

theorem holomorphic_implies_analytic_proof : holomorphicImpliesAnalytic := by
  intro n F _ _ _ f y h
  let e := (Module.finBasis ℂ F).equivFunL
  obtain ⟨D, hD, o, m⟩ := eventually_nhds_iff.1 h
  have a : AnalyticAt ℂ (fun x j => e (f x) j) y := AnalyticAt.pi fun j => operatorModel2.analyticOnNhd_of_differentiableOn5 (fun x => e (f x) j) D o
    (fun x k => (differentiableAt_pi.1 (e.differentiableAt.comp x (hD x k)) j).differentiableWithinAt) y m
  exact ((e.symm.toContinuousLinearMap.analyticAt _).comp a).congr (.of_forall fun x => e.symm_apply_apply (f x))

end ProjectiveVarieties2.OperatorModel
