/- Reading edition
Shows that the integer offset action on residues transfers a paired family to a scaled
partition family with error at most the fifth low-digit sum, given size bounds on moduli
and offsets.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
import P.Zeta.S.ShearPairApproximation
import P.Zeta.C.CarryWraparoundCounting
import P.Zeta.C.ChainedConstantFamilies
import P.Zeta.A.ApproximationErrorBudgetPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.OffsetActionApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem offset_action_le_scaled_partition {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : StructuralData w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => addLift Z (T γ)) (pushNodeFamily q' v ρ₀ Y) (scaledPartitionFamily2 ((r : ℝ≥0) + ρ₀) T) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hR : ShearPairBounds.TransformedCarryBounds v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) hScaled8.1) _, CarryWraparoundCounting.card_nonzero_prefix_product_le hScaled8 v T hT hnm,
      CarryWraparoundCounting.log_card_prefix_image_le hScaled8 v T hq hΓ⟩
  have hTransferInput := ShearPairBounds.shearPair_le_pairedFamily (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => prefixRows v i) (fun _ _ => rfl) hR
  have hTransferCert := TransferCertificate.le_of_close_right hTransferInput (ChainedConstantFamilies.chain_add_controlled_by_scaled (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => addLift Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨addLift Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [addLift] using this
    · funext α
      simp [addLift]
  have hTransferBijection := TransferCertificate.le_push_left (actPair := fun Z γ => addLift Z (T γ)) hbij (fun _ _ => rfl) hTransferCert
  have hRhoTransfer := ApproximationErrorBudget.scaled_approx_error_le_level_five hScaled8 hρ
  exact TransferCertificate.le_mono_error2 hTransferBijection (by simpa using hRhoTransfer)

end ZetaTheory.GradedFlag.OffsetActionApprox
