/- Reading edition
Combines a lift bound for u against a constant family, one for v against v1, and a
Gram-type inequality to bound u against K·v1 with a square-root error term.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.CutOutOfConstantShift
public import P.Zeta.C.CutOutControlledApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2}

theorem le_smul_of_le_const_of_gram_bound {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : StructuralData w Γ)
    (v₁ : StructuralData w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ errorTerm9 : ℝ} (h₁ : Le act u (StructuralData.scaledPartitionFamily K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 v) ≤ δ₃)
    (h₄ : ∀ X : SampleDomain → Γ, Uniform2 X → pairing2 (u.Y X) (partitionValue w.A.toEquivariantModel X) - errorTerm9 ≤ pairing2 (u.Y X) (v.Y X)) :
    Le act u (StructuralData.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * errorTerm9 + 2 * K * δ₃ * TransferCertificate.familyNorm u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := TransferCertificate.add_le_two_pow (TransferCertificate.le_smul h₂ K) h₁
  have hC := TransferCertificate.le_smoothing hA K
  have hR := TransferCertificate.le_of_close_right hC (CutOutApprox.controlledApprox_const_add_zero v₁ K)
  have hL := TransferCertificate.le_of_close_left hR (CutOutApprox.controlledApprox_cutOut_add u v K h₃ h₄)
  exact TransferCertificate.le_mono_error2 hL (le_of_eq (by ring))

end ZetaTheory.Filter
