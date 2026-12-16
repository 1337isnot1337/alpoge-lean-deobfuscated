/- Reading edition
Builds PrimeDefects from local prime functionals on a SchemeDimensionModel, then
constructs a witness for HasGaussianFiltrationModel from MinimalFlatLiouvilleData.
-/

module

public import P.Auxiliary.U.UltralimitSchemeTransformationLaws
public import P.Auxiliary.D.DisjointPathContextInvariance
public import P.Auxiliary.P.PrimeValuationsAndTransportDefects
public import P.Auxiliary.A.AdditivePrimeFunctionalConstruction
public import P.Auxiliary.L.LocalToGlobalPrimeDefects
public import P.Auxiliary.H.HomogeneousFlatWitnessExistence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem exists_primeDefects (C : MinimalFlatLiouvilleData) (Z : SchemeDimensionModel C.F) : ∃ Δ,
    PrimeDefects PartitionPath.IsPosAdapted (integratedColumnDimension Z.F) Δ := by
  refine exists_prime_defects_of_local _ fun I E P hP => ?_
  refine exists_additive_prime_functionals I E _ (Z.integrated_column_dimension_sum I E)
      (Z.integrated_dimension_diagonal I E) P hP (primeFunctional C Z I E) (fun ℓ hℓ => ?_)
    (prime_functional_entropy_bound C Z P hP)
  have hp := hP ℓ hℓ
  rw [prime_functional_eq_q C hp Z]
  set Φ := primeValuationFamily C hp Z I E
  exact ⟨⟨Φ.q_mono, Φ.q_glue_mono, Φ.q_column_scale_invariant hp.ne_zero (prime_valuation_smul_prime C hp),
      Φ.q_renaming_invariant, Φ.q_context_invariant, Φ.q_shift_left,
    Φ.q_le_integrated_column_dimension Z⟩, Φ.q_sum_subadditive, Φ.q_doubling⟩

theorem gaussianFiltrationModel_of_witness (C : MinimalFlatLiouvilleData) (Z : SchemeDimensionModel C.F) : HasGaussianFiltrationModel :=
  let ⟨Δ, hΔ⟩ := exists_primeDefects C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem exists_gaussianFiltrationModel (C : MinimalFlatLiouvilleData) : HasGaussianFiltrationModel :=
  let ⟨Z⟩ := exists_witness_of_pos_homogeneous C.F (C.posHomogeneous _ C.mem)
  gaussianFiltrationModel_of_witness C Z

end AuxiliaryTheory.PlanarValuation
