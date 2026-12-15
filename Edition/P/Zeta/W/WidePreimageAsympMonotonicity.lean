/- Reading edition
Shows that the scaling ratios are at most one and deduces that the asymptotic monotonicity
property of a graded family transfers to its wide preimage construction.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.StackAsympMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem segment_coefficient_le_one3 (β : ℝ) (r : ℕ) (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold shiftedLevelCount
  exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ segmentDegree β r + 2 * r by omega)

theorem asymp_monotone_wide_preimage {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : AsympMonotone y S Λ e) :
    AsympMonotone (stackScaledComap (β := β) y) S ((segmentDegree β r + 1) * Λ) ((segmentDegree β r + 1) * e) := by
  have hl : ∀ l : Fin (segmentDegree β r + 1), AsympMonotone (StructuralData.smul (levelFraction β r l) y) S Λ e := fun l => by
    have ht : ((levelFraction β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast segment_coefficient_le_one3 β r l
    exact asympMonotone_mono (asympMonotone_smul3 _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := asymp_monotone_stack hl
  push_cast at hp
  exact asympMonotone_comap _ hp

end ZetaTheory.SieveParams.WideScaleTransfer
