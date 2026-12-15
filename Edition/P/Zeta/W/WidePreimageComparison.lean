/- Reading edition
Shows level fractions are at most one and that a closeness relation between two box
families is preserved after passing to their weighted wide preimages.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WidePreimageComparison

open ZeroEstimates AuxiliaryTheory ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem level_weight_le_one {β : ℝ} {r : ℕ} (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction
  have hle : segmentDegree β r - (l : ℕ) + r ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
  rcases Nat.eq_zero_or_pos (shiftedLevelCount β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem ceil_sixty_mul_div_beta_bounds {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => Q)} {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le liftAdd ξ y δ) :
    Le liftAdd (stackScaledComap (β := β) ξ) (stackScaledComap (β := β) y) (δ * Real.sqrt (segmentDegree β r + 1)) := by
  have hl : ∀ l : Fin (segmentDegree β r + 1), Le liftAdd (ξ.smul (levelFraction β r l)) (y.smul (levelFraction β r l)) δ := by
    intro l
    refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul h _) ?_
    have h1 : ((levelFraction β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast level_weight_le_one l
    have h0 : (0 : ℝ) ≤ levelFraction β r l := (levelFraction β r l).2
    nlinarith
  have hc := TransferCertificate.le_comap_equiv_left (TransferCertificate.le_comap_right (TransferCertificate.le_stack hl) (TransferCertificate.uniform_fibers_equiv (wideBoxEquiv (Φ := Φ) (β := β) (r := r) q)))
    (wideBoxEquiv (Φ := Φ) (β := β) (r := r) Q)
  refine TransferCertificate.le_mono_error2 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end ZetaTheory.SieveParams.WidePreimageComparison
