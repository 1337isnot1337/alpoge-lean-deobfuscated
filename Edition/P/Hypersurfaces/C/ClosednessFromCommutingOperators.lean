/- Reading edition
Combines box estimates with polynomial evaluation on commuting operators and an auxiliary
hypothesis to establish the model's closedness condition for homogeneous forms.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.A.AnticommutingOperatorPerturbations
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel
open MvPolynomial

theorem closed_of_box_and_commuting_eval : SmoothnessLaws → CommutingPolynomialEvaluation2 → OffTangentKernelVector → NonTangentKernelSeparation := by
  intro hBase hStep exists_prescribed_orders n S _ _ M d F ξ hd hF hξ hMain
  have L := hBase n S M
  have cp : ∀ i j, Commute ((2 : ℂ) • M.c (.inr i)) (M.p' j) := fun i j =>
    (((show Commute (M.c (.inr i)) (M.c' (.inl j)) from sub_eq_zero.1 ((M.alg.anticomm _ _).trans (by simp))).sub_right (M.alg.comm _ _)).smul_right _).smul_left _
  obtain ⟨ρ, hρ⟩ := hStep (Fin n ⊕ Fin n) (Module.End ℂ S) (Sum.elim (fun i => (2 : ℂ) • M.c (.inr i)) M.p') (by
    rintro (i | i) (j | j)
    exacts [((M.alg.comm _ _).smul_right _).smul_left _, cp i j, (cp j i).symm, (L.pp i j).2.2])
  have hp : ∀ j, ρ (X (.inr j)) = M.p' j := fun j => hρ _
  obtain ⟨q, hq, hw⟩ := exists_prescribed_orders n S M d F ξ (ρ.comp (rename .inl)) hd (fun i => by rw [AlgHom.comp_apply, rename_X]; exact hρ _) hF hξ hMain
  have em : M.m = ρ.comp (aeval fun i => X (.inl i) + (2 : ℂ) • X (.inr i)) := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, hρ, hp, M.mapX, SectionHilbertModel.p', Sum.elim_inl]
    module
  choose Φ hΦ using OperatorPerturbations.exists_aeval_shift_eq_rename_add_sum (ι := Fin n)
  have e : ∀ g, ρ (rename .inl g + ∑ j, X (.inr j) * Φ g j) = M.m g := fun g => by rw [em, AlgHom.comp_apply, hΦ]
  have ce : ∀ s r, Commute (M.e s) (ρ r) ∧ Commute (M.e' s) (ρ r) := fun s r =>
    ⟨OperatorPerturbations.commute_map_of_commute_X2 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.eCommute s _).1.smul_right _, (L.ep_commute s i).2.1]) r,
      OperatorPerturbations.commute_map_of_commute_X2 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.eCommute s _).2.2.1.smul_right _, (L.ep_commute s i).2.2.2]) r⟩
  obtain ⟨u, h1, h2⟩ := OperatorPerturbations.exists_kernel_vector_preserving_functional (ρ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* Module.End ℂ S) (fun i => M.e (.inl i)) (fun i => M.e (.inr i)) (fun i => M.e' (.inr i))
    (fun i r => (ce _ r).1) (fun i r => (ce _ r).1) (fun i r => (ce _ r).2) (fun i j => M.isActiveSlot.anti _ _) (fun i j => M.isActiveSlot.anti _ _)
    (fun i j => (M.isActiveSlot.isActiveSlot _ _).trans (by simp)) (fun i j => (M.isActiveSlot.isActiveSlot _ _).trans (by simp)) (fun j => X (.inr j)) (fun i => rename .inl (pderiv i F))
    (fun i => Φ (pderiv i F)) (rename .inl ξ + ∑ j, X (.inr j) * Φ ξ j) M.l M.evalELeft q hq
  simp only [RingHom.coe_coe, e, hp] at h1 h2
  refine ⟨u, h1, h2.trans ?_⟩
  have lp : ∀ j v, M.l (M.p' j v) = 0 := fun j v => by
    rw [SectionHilbertModel.p', LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, M.evalCRight, sub_self, smul_zero]
  rw [AlgHom.comp_apply] at hw
  rw [← e, map_add, LinearMap.add_apply, hw, map_add, M.evalW, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [map_mul, hp, Module.End.mul_apply, lp]
end SmoothHypersurfaces2.OperatorModel
