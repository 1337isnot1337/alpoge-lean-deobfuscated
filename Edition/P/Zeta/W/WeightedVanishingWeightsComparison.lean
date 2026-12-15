/- Reading edition
Establishes a controlled approximation relating the weighted stack of graded families from
vanishing weights to a construction on graded flags.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.W.WeightedPushedFamilyValuation
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ShiftedGridComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem weightedStack_weights_controlledApprox (w : ZeroEstimates.Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.VanishingWeights sc q (a φ)) :
    ControlledApprox (descendingWeightedStack r (StructuralData.stack fun φ => (J φ).toRationalApproximantFamily.toStructuralData))
      (GradedFlag.weightedStackFamily (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → SampleDomain → ZMod q := fun α o => X o α
  obtain ⟨hV, hFamilyCondition⟩ := nondegenerate_family_iff.1 (show Uniform2 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_flatSubcone_of_indep hFamilyCondition (x := fun α => (J α.1).toRationalApproximantFamily.toStructuralData.Y (V α))
    (fun α => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((J α.1).toRationalApproximantFamily.toStructuralData.mean _ (hV α)), (J α.1).toRationalApproximantFamily.toStructuralData.fix _ (hV α)⟩)
  have e : (descendingWeightedStack r (StructuralData.stack fun φ => (J φ).toRationalApproximantFamily.toStructuralData)).Y X =
      (GradedFlag.weightedStackFamily (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (coneSum Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        coneSum Finset.univ fun φ : σ => (J φ).toRationalApproximantFamily.toStructuralData.Y (V (φ, l))) =
      coneSum Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toRationalApproximantFamily.toStructuralData.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toRationalApproximantFamily.toStructuralData.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.finsetBoxSum_embedding (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.finsetBoxSum_prod (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toRationalApproximantFamily.toStructuralData.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (AuxiliaryTheory.PrimeCoordinates.smul_box_sum ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toRationalApproximantFamily.toStructuralData.Y (V (φ, l))).symm
  rw [e, dist_self]

end ZetaTheory.DefectVanishesOn.ShiftedGridComparison
