/- Reading edition
Shows that both exceptional and global height inequalities hold for growth functions above
an eleven times jumped bound, and deduces the explicit computable inequalities.
-/

import P.GeometricBounds.I.IteratedGrowthConeHeightReduction
import P.GeometricBounds.A.AuxiliaryParameterEstimateAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle
import P.Arithmetic.A.AssembledExplicitInequalities
import P.Vojta.C.ComputabilityOfGrowthAmplification
import P.Arithmetic.T.TowerHeightByDistinctCoordinates
import P.Arithmetic.H.HeightTransferWithLiftedSizeBounds
import P.Arithmetic.P.PowerSectionLiftStep
import P.Arithmetic.E.ExceptionalHeightBoundBySizeCases
import P.Arithmetic.G.GlobalHeightTransferFromExceptionalBound
import P.Arithmetic.T.ThreePointProjectiveHeightBound

namespace ArithmeticCore.HeightTransfer2

open V.Vojta MilnorWood2 MilnorWood2.CombinedExplicitBoundsForm

theorem height_inequalities_hold_above {G₀ G : ℕ → ℕ} (h₀ : Good G) (hDomination : ∀ b, G₀ b ≤ G b) (v : ProofSteps.chartBoundsStatement G₀) :
    HoldsAbove (jump2^[11] G) fun H => ExceptionalHeightInequality H ∧ GlobalHeightInequality H := by
  have t := assemble_quantitative_inputs (h₀.jump_iterate_step_bounded 3) fun _ h => size_holds_of_iterated_lift _ _ ⟨h₀, h⟩
  have le := fun b => ((hDomination b).trans (h₀.jump_iterate_mono 0 3 b)).trans ((h₀.jump_iterate_step_bounded 3).le_jump b)
  have hIterUnfold : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [hIterUnfold]
  generalize jump2 (jump2^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump2.jump2.jump2.jump2
  have up := fun b => (((h₄.le_jump b).trans (h₄.jump2.le_jump b)).trans (h₄.jump2.jump2.le_jump b)).trans
    (h₄.jump2.jump2.jump2.le_jump b)
  have small := Cone.bounded_section_after_four_jumps t CombinedExplicitBoundsForm.log_jacobian_and_span_steps Cone.cone_height_reduction_steps
  have additionLawsExistIff := (((t.additionLawsExistIff.next h₄).next h₄.jump2).next h₄.jump2.jump2).next h₄.jump2.jump2.jump2
  generalize jump2 (jump2 (jump2 (jump2 H))) = K at h₈ up small additionLawsExistIff
  have hFirstLift := h₈.holds_above_succ_of_lift 0 fun _ h => intermediate_height_bound_of_lift G₀ _ _ (fun b => (le b).trans (up b)) h (additionLawsExistIff.at h₈ 0) v
  have hSecondLift := h₈.holds_above_succ_of_lift 1 fun _ h => power_section_lift_holds _ _ h (additionLawsExistIff.at h₈ 1) (small.at h₈ 1)
  have hNextLift := (h₈.holds_above_succ_of_lift 2 fun _ h => exceptional_height_bound_of_cases _ _ h (hFirstLift.at h₈ 2) (hSecondLift.at h₈ 2)).next h₈
  have h₉ := h₈.jump2
  have hAdditionLaws := (additionLawsExistIff.next h₈).at h₉ 0
  have tr := h₉.jump2.holds_above_succ_of_lift 0 fun _ h => global_height_bound_of_exceptional _ _ _ h₉ h hAdditionLaws
    (geodesic_profile_to_matrix_descent _ _ (tower_height_bound5 t.lift t.etale t.dual t.ext _ h₉ hAdditionLaws)) (hNextLift.at h₉ 0)
  exact fun H' h => ⟨((hNextLift.next h₉).next h₉.jump2) H' h, (tr.next h₉.jump2) H' h⟩

theorem explicit_inequalities_hold : ExplicitInequalities2 := by
  have eq : const = jump2^[11] ProofSteps.heightThreshold5 := by
    rw [const, ProofSteps.heightThreshold5, V.Main7.strongAckermannBound, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump2^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computable_amplify_growth _ ih
  have h := height_inequalities_hold_above (G := ProofSteps.heightThreshold5) (ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.combined_computable_growth_bound.1.jump_iterate_step_bounded 3) (fun _ => le_rfl)
    ProofSteps.explicit_inequalities_hold.2.2.1
  rw [ExplicitInequalities2, eq]
  exact ⟨all _ ProofSteps.explicit_inequalities_hold.2.1 11, h _ fun _ => le_rfl⟩

end ArithmeticCore.HeightTransfer2
