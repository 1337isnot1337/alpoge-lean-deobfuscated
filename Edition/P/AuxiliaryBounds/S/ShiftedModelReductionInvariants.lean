/- Reading edition
Establishes controlled approximation for two shifted model families, proves constancy of
their reduced norms and Gram pairing, and identifies their values at the base parameter.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.ShiftedCoordinateRenaming
public import P.AuxiliaryBounds.I.IntegerLiftComparison
public import P.AuxiliaryBounds.E.ExtendedBandProfileAdmissibility
public import P.AuxiliaryBounds.E.ExtendProfileUpdateSwap
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShiftedModelComparison

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem controlled_approx_first_model (v : construction3.C) : construction3.D.ControlledApprox (construction3.D.ul v) (construction3.shiftedPointToModel v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := construction3.hD
  refine ⟨w.galoisIntegerLift 1 (construction3.D.shiftedX v), ShiftedCoordinateRenaming.loc_shifted_integer_lift construction3 v, ?_,
    TwoCoordinateReindexing.good_combined_point_update K I.ok I.exists_uniform_multiplier_of_lifts construction3.hD Λ (construction3.D.shiftedX v) (ShiftedCoordinateRenaming.nondegenerate_shifted_x construction3 v)⟩
  show prob (fun o => w.galoisIntegerLift 1 (construction3.D.shiftedX v) o ≠ w.galoisIntegerLift 1 construction3.D.frame4.X o + construction3.D.ul v * w.galoisIntegerLift 1 (construction3.D.frame4.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact IntegerLiftComparison.prob_shifted_lift_mismatch_le construction3 v

theorem controlled_approx_second_model (v : construction3.C) : construction3.E.ControlledApprox (construction3.D.ul v) (construction3.shiftedModelPoint v) := by
  obtain ⟨-, -, hXE, -, -, hEAux, -, -⟩ := construction3.hE
  have hK := BandProfileExtension.extended_band_profiles_admissible K AlgNumbers I.ok.2 pos I.hPosInjective
  refine ⟨w.galoisIntegerLift 1 (construction3.D.shiftedX v), ShiftedCoordinateRenaming.loc_shifted_integer_lift construction3 v, ?_,
    TwoCoordinateReindexing.good_combined_point_update K hK I.exists_uniform_multiplier_of_lifts construction3.hE construction3.graded2 (construction3.D.shiftedX v) (ShiftedCoordinateRenaming.nondegenerate_shifted_x construction3 v)⟩
  show prob (fun o => w.galoisIntegerLift 1 (construction3.D.shiftedX v) o ≠ w.galoisIntegerLift 1 construction3.E.frame4.X o + construction3.D.ul v * w.galoisIntegerLift 1 (construction3.E.frame4.U (.inr ())) o) ≤ _
  rw [hXE, hEAux]
  exact IntegerLiftComparison.prob_shifted_lift_mismatch_le construction3 v

theorem updated_model_satisfies_condition : construction3.E.IsAdmissibleWithSwappedWeights construction3.u' := by
  classical
  obtain ⟨hτ, -⟩ := construction3.hE
  have hK := BandProfileExtension.extended_band_profiles_admissible K AlgNumbers I.ok.2 pos I.hPosInjective
  have ha' := ExtendProfileSwap.extendProfile_update_eq_comp_swap pos I.hPosInjective α₀ x y I.hPosEqX I.hYNotInRange σ (slotProfiles K)
  have ha'' : Setup2.extendProfile (Function.update pos α₀ y) σ (slotProfiles K) =
      Setup2.extendProfile pos σ (slotProfiles K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := TwoCoordinateReindexing.good_combined_point_swap K hK I.exists_uniform_multiplier_of_lifts construction3.hE ha'' construction3.updatedFamily
  unfold CapData.IsAdmissibleWithSwappedWeights
  rw [hτ]
  convert h
  rfl

theorem reduced_first_norm_eq_base (v : construction3.C) : norm2 (w.restrictValue p (construction3.shiftedPointToModel v)) = norm2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := ShiftedCoordinateRenaming.exists_common_rename_model_points construction3 v
  have h1 : norm2 (w.restrictValue p (g • Λ.point2 X)) = norm2 (g • Λ.point2 X) := (LocalExpansionData.degree_reduce _ _ _).2
  have h2 : norm2 (w.restrictValue p (Λ.point2 X)) = norm2 (Λ.point2 X) := (LocalExpansionData.degree_reduce _ _ _).2
  rw [hx, ShiftedCoordinateRenaming.pulled_signature_at_base construction3, h1, h2, TransvectionSymmetry.normFromZero_smul_eq]

theorem reduced_second_norm_eq_base (v : construction3.C) : norm2 (w.restrictValue p (construction3.shiftedModelPoint v)) = norm2 (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := ShiftedCoordinateRenaming.exists_common_rename_model_points construction3 v
  have h1 : norm2 (w.restrictValue p (g • construction3.graded2.point2 X)) = norm2 (g • construction3.graded2.point2 X) := (LocalExpansionData.degree_reduce _ _ _).2
  have h2 : norm2 (w.restrictValue p (construction3.graded2.point2 X)) = norm2 (construction3.graded2.point2 X) := (LocalExpansionData.degree_reduce _ _ _).2
  rw [hu, ShiftedCoordinateRenaming.graded_model_point_at_base construction3, h1, h2, TransvectionSymmetry.normFromZero_smul_eq]

theorem inner_eq_integral_mul (v : construction3.C) :
    pairing2 (w.restrictValue p (construction3.shiftedPointToModel v)) (w.restrictValue p (construction3.shiftedModelPoint v)) = pairing2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := ShiftedCoordinateRenaming.exists_common_rename_model_points construction3 v
  have hr : ∀ z : w.W.M.F, w.restrictValue p (g • z) = g • w.restrictValue p z := fun z => LocalExpansionData.reduce_action _ _ g z
  rw [hx, hu, ShiftedCoordinateRenaming.pulled_signature_at_base construction3, ShiftedCoordinateRenaming.graded_model_point_at_base construction3, hr, hr, inner_smul_smul2]

theorem first_model_base_eq_pointToModel : construction3.shiftedPointToModel construction3.D.c₀ = Λ.point2 X := by
  exact ShiftedCoordinateRenaming.pulled_signature_at_base construction3

theorem second_model_base_eq_selected : construction3.shiftedModelPoint construction3.D.c₀ =
    K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [ShiftedCoordinateRenaming.graded_model_point_at_base construction3]
  exact construction3.hFamilyOnPositions X (Restrict2.nondegenerate_comp_injective AlgNumbers pos I.hPosInjective X I.exists_uniform_multiplier_of_lifts)

theorem updated_model_eq_reselected : construction3.u' = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α)) (K.extension_of_admissible_moduli fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact construction3.hFamilyOnUpdatedPositions X (Restrict2.nondegenerate_comp_injective AlgNumbers _ (ShiftedCoordinateRenaming.injective_update_of_not_mem_range2 I.hPosInjective I.hYNotInRange) X I.exists_uniform_multiplier_of_lifts)

end ShiftedModelComparison

end ZeroEstimates.Field.Quantitative2.LowerBound
