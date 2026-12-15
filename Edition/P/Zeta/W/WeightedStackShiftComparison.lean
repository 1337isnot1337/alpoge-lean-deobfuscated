/- Reading edition
Transfers a shifted comparison between graded families to their weighted stacks,
multiplying the normalized error coefficient by r.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.WeightedStackComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.DefectVanishesOn

theorem weightedStack_shift_le {w : Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : StructuralData w (Box fun _ : σ => Q)} {y : StructuralData w (Box fun _ : σ => q)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Le liftAdd ξ y (δ * Real.sqrt (Fintype.card σ))) :
    Le liftAdd (descendingWeightedStack r ξ) (descendingWeightedStack r y) (r * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) := by
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  have h1 := TransferCertificate.le_stack fun l : Fin (r + 1) => TransferCertificate.le_smul h (((r - (l : ℕ) : ℕ) : ℝ≥0))
  have h2 := TransferCertificate.le_comap_right (TransferCertificate.le_comap_equiv_left h1 (stageBoxEquiv σ r Q))
    (TransferCertificate.uniform_fibers_equiv (stageBoxEquiv σ r q))
  refine TransferCertificate.le_mono_error2 h2 ?_
  have hbound : ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 ≤
      ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
    calc ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2
        ≤ ∑ _l : Fin (r + 1), ((r : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 := by
          gcongr with l
          exact_mod_cast Nat.sub_le r l
      _ = ((r : ℝ) + 1) * ((r : ℝ) ^ 2 * δ ^ 2 * (Fintype.card σ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          ring
      _ = ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2)
      ≤ Real.sqrt (((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = (r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1))) := Real.sqrt_sq (by positivity)

end ZetaTheory.DefectVanishesOn.WeightedStackComparison
