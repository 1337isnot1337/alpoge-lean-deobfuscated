/- Reading edition
Constructs prime-defect data for a model derived from minimal flat Liouville data and uses
it to transport minimal flat data into an assembled model structure.
-/

module

public import P.Auxiliary.N.NormalizedScoreStructuralLawsPart2
public import P.Auxiliary.C.ContextInvarianceOfLimitValuesPart2
public import P.Auxiliary.P.PrimeValuationFamilyBoundsPart2
public import P.Auxiliary.U.UpgradeToAdditiveNormalizedPart2
public import P.Auxiliary.S.SchemeModelAdditiveFunctionalsPart2
public import P.Auxiliary.H.HomogeneousFlatWitnessExistencePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem exists_primeDefects (C : MinimalFlatLiouvilleData) (Z : SchemeDimensionModel C.F) :
    ∃ Δ, PrimeDefects PartitionPath.ImportedChain (integratedColumnDimension Z.F) Δ := by
  refine exists_prime_defects_of_local _ fun I E P hP => exists_additive_prime_functionals I E _ (Z.integrated_column_dimension_sum I E)
    (Z.integrated_dimension_diagonal I E) P hP (primeFunctional C Z I E) (fun ℓ h => ?_) (prime_functional_entropy_bound C Z P hP)
  rw [prime_functional_eq_q C (hP ℓ h)]
  let Φ := primeValuationFamily C (hP ℓ h) Z I E
  exact ⟨⟨Φ.q_mono, Φ.q_glue_mono, Φ.q_column_scale_invariant (hP ℓ h).ne_zero fun p hp _ _ T hT =>
    prime_valuation_smul_prime C (hP ℓ h) p hp T hT, Φ.q_renaming_invariant, Φ.q_context_invariant, Φ.q_shift_left, Φ.q_le_integrated_column_dimension Z⟩,
    Φ.q_sum_subadditive, Φ.q_doubling⟩

theorem transportModel (C : MinimalFlatLiouvilleData) : HasGaussianFiltrationModel := by
  obtain ⟨Z⟩ := exists_witness_of_pos_homogeneous C.F (C.of_le_const_level _ C.mem)
  obtain ⟨Δ, hΔ⟩ := exists_primeDefects C Z
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

end AuxiliaryTheory.PlanarValuation
