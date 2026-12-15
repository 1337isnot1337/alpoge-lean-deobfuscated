/- Reading edition
Derives the chained implication between the main intermediate statements from the
hypothesis that no map with an invariant fibration admits a dense family of compatible
points.
-/

import P.AdditionalResults.D.DependentMonomialsInHomogeneousForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground
open BoundContext (embed2)
variable {κ : Type} [Field κ]

theorem implication_chain_of_fibration_exclusion (false_of_fibration_and_dense_points : ∀ {κ : Type} [Field κ] {f : HomogeneousSelfMap κ 2} {Y : Set (PointParamIndex → κ)}, HasInvariantPencil f → AvoidsForms Y → ExtendedDegreeCondition f Y → False) : FrameGluingFromCases := fun hAnalyticCase mem denseCase hWitness18 hDichotomy3 κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu scaleChain cl down tt fx => by
  have hNotPiNorm := fun h => false_of_fibration_and_dense_points h down fx
  have piNorm := fun h => (hDichotomy3 κ f d2 kt Y cl h down tt).resolve_right hNotPiNorm
  have fj := (CoordDual.of_homogeneous_ne_zero f.jacobian_det_is_homogeneous f.jacobian_det_ne_zero2).1
  by_cases h : hasBasicBound f f.base_scale_input
  · exact piNorm ((hAnalyticCase κ f d2 h).resolve_right hNotPiNorm)
  obtain ⟨E, hE, hEDvd, hENotBasic⟩ : ∃ E, Prime E ∧ E ∣ f.base_scale_input ∧ ¬ hasBasicBound f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := hWitness18 κ Ω f d2 P p φ e N Z₂ E j nu hE hEDvd hENotBasic v
    exact piNorm ((mem κ f d2 b E hb).resolve_left hENotBasic)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [HomogeneousSelfMap.pow_zero2, HomogeneousSelfMap.one_pull]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, pull_pow_add2, f.pow_one2] at ha
      exact (congrArg (aeval · _) hc).trans ((aeval_smul_of_is_homogeneous ((f.pow i).pull_is_homogeneous (fj.of_dvd3 hEDvd).2) c _).trans
        (mul_eq_zero_of_right _ ((f.aeval_pull _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (hNotPiNorm (denseCase κ f d2 _ O E scaleChain hE (fj.of_dvd3 hEDvd) hENotBasic fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end SupplementaryConditions.TraceForms
