/- Reading edition
Shows that pulling a stack of vanishing weight families back along a balanced map yields a
filtered shift with error proportional to the coordinate count.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem balanced_comap_stack_filtered_shift {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α))
    (g : Γ → Box Q) (hg : isBalancedMap g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    HasUniformBoundedApproximation (comap2 g hg (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have hNondegGX : Uniform2 fun o => g (X o) := nondegenerate_comp_balanced hg X hX
  have hCoordNondegGX : ∀ α, Uniform2 fun o => g (X o) α := ZeroEstimates.nondegenerate_component3 (X := fun α o => g (X o) α) hNondegGX
  choose u hu hd using fun α => (J α).toRationalApproximantFamily.approx _ (hCoordNondegGX α)
  refine ⟨coneSum Finset.univ u, ?_, ?_⟩
  · have hUnivBound : IsBoundedBy (coneSum Finset.univ u) (∑ _α : σ, sc.G) :=
      relation_finset_box_sum (r := fun x a => IsBoundedBy x a) EventMeasure.isBoundedBy_zero
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine hUnivBound.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (coneSum Finset.univ u) ((comap2 g hg (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := dist_finset_box_sum_le_sum_dist _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift
