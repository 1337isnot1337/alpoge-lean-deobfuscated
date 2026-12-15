/- Reading edition
Shows that a convex reweighted product of stacked supply families approximates the stacked
target family within the fifth low-digit sum times √|σ|, assuming admissible decreasing
profiles.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.ProductInterpolation
public import P.Zeta.S.SingleCoordinateInterpolation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem reweightProduct_stack_approx : ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → PrimePowerApproximation.isAdmissible2 sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ZeroEstimates.IsDecreasingProfile sc.n (p α) ∧ ZeroEstimates.IsDecreasingProfile sc.n (g α) ∧ ZeroEstimates.IsDecreasingProfile sc.n (g' α) ∧ ZeroEstimates.IsDecreasingProfile sc.n (top α)) →
    (∀ α, inducedMap.IsBandConstant (p α) ∧ inducedMap.IsBandConstant (g α) ∧ inducedMap.IsBandConstant (g' α) ∧ inducedMap.IsBandConstant (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile sc.n a → inducedMap.IsBandConstant a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q a)) ∧
      (∃ ζ : CellStableFamily w sc (q α) a, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc (q' α) a, PrimePowerApproximation.CellApproximationBounds ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, CellStableFamily w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, CellStableFamily w sc (q' α) (g α))
      (ζ : ∀ α, CellStableFamily w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) → (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₂ α)) → (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    TransferCertificate.ControlledApprox (TransferCertificate.push (reweightProduct lam (1 - lam) (StructuralData.stack fun α => (ζ₁ α).toStructuralData) (StructuralData.stack fun α => (ζ₂ α).toStructuralData)))
      (StructuralData.stack fun α => (ζ α).toStructuralData) (PrimePowerApproximation.lowDigitSum sc 5 * √(Fintype.card σ)) := by
  intro w sc inducedMap σ _ _ q q' _ _ p g g' top lam hLamBound hT hApply _ hst hTRange hg hg' hGPairCondition hgg' hp hPAux htop hsup
    hqScaledLe hqLeExp ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hWeightedFamily := ProductInterpolation.reweightProduct_controlled (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toStructuralData)
    (G := fun α => (ζ₂ α).toStructuralData) (H := fun α => (ζ α).toStructuralData) (e := fun _ => PrimePowerApproximation.lowDigitSum sc 5) (fun _ => hLowDigitSumFiveNonneg)
    (fun α _ _ hAlphaCondition => ProductInterpolation.interpolation_dist_le hLamBound hT hApply (hst α) (hTRange α) (hg α) (hg' α) (hGPairCondition α)
      (hgg' α) (hp α) (hPAux α) (htop α) (hsup α) (hqScaledLe α) (hqLeExp α) (hζ₁ α) (hζ₂ α) (hζ α) hAlphaCondition)
  intro X hX
  refine (hWeightedFamily X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hLowDigitSumFiveNonneg]
  ring

end ZetaTheory.BlockIndex3
