/- Reading edition
Shows that projecting a graded family evaluation plus a scaled partition element onto the
evaluation coordinate's stabilizer recovers the original evaluation under joint
nondegeneracy.
-/

module

public import P.Zeta.G.GradedFamilyConstructions
public import P.Zeta.M.MeanZeroPartitionBracketLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MixedCoordinateComparison
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {w : Setup2}

theorem stabilizer_proj_box_partition_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : StructuralData w Δ) (C : SampleDomain → Γ) (Z : SampleDomain → Δ)
    (hNondegenerate13 : Uniform2 (pair2 C Z)) (ρ : ℝ≥0) :
    stabilizerProj Z (y.Y Z ⊞₂ ρ • partitionValue w.A.toEquivariantModel C) = y.Y Z := by
  obtain ⟨hC, hNondegFst, hPairIndep3⟩ := nondegenerate_pair_iff.1 hNondegenerate13
  exact SelectedCoordinatePairs.HasUniformPathApproximation.proj_add_smul_partition w.A hNondegFst.1 hC.1 hPairIndep3.symm (y.mean Z hNondegFst) (y.fix Z hNondegFst) ρ

end ZetaTheory.MixedCoordinateComparison
