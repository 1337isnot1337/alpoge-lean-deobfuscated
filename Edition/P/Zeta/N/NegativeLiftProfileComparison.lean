/- Reading edition
Obtains an inverse-power bound for a comparison involving the larger profile at X plus Y
and the smaller profile at a lift of −X.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem neg_lift_profile_comparison_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) k
  obtain ⟨c₁, h₁⟩ := PerturbationTransfer.integer_lift_sub_exception_le (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hRatMul hDet hf1 hOneLeF hfb hRBound hR1 hRb hS hS' hU
  have hVU := PerturbationTransfer.nondegenerate_translated_neg_lift_pair E r e hTailBound X Y H H' T hU
  have hW := PerturbationTransfer.nondegenerate_neg_lift E r e hTailBound X Y H H' T hU
  have hNegXEstimate := h₁ E (hE.mono (by omega)) e (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.addLiftedResidues X Y) hW
  have hc : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hIntervalSpec := ZetaTheory.RealizationSystem.dist_shift_box_add_of_profile_le E.ℛ (a := s₀) (a' := s₁) hc
    ⟨hRatMul.1, hRatMul.2.1, E.g, E.width_params_exist, E.hAdmit, hRatMul.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.width_params_exist, E.hAdmit, hf1.2.2.2.1⟩
    hs hOneLeF.2.2.2.2 hf1.2.2.2.2 hOneLeF.2.2.2.2 hVU hW (-1) (Or.inr rfl) hNegXEstimate
  have he := h₀ E (hE.mono (by omega))
  refine (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans ?_
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero, box_comm (E.ℛ.evalOrZero s₁ _ _), box_comm (E.ℛ.evalOrZero s₁ _ _), dist_comm]
  exact hIntervalSpec.trans he

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates

end
