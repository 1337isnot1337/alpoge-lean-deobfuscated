/- Reading edition
Uses a step realization of a partition filtration model with product extensions over
disjoint index sets to compute dimensions of combined subobjects and establish a chain
property.
-/

module

public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2
public import P.Auxiliary.B.BasicGeneratedSubspaceDimension
import P.Auxiliary.P.ProductPathPullbackComparisonPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

open Congruence2 in
theorem dim_product_of_disjoint_supports (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m : StepRealization ρ) {I I' : Finset BinaryIndex}
    (hd : Disjoint I I') (w : ProductExtension r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : BasicGenerated (supportedSteps PartitionPath.ImportedChain m.F I) ι S) (hT : BasicGenerated (supportedSteps PartitionPath.ImportedChain m.F I') κ T) :
    FiniteRankModel.size2 (M := m.W.N) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  obtain ⟨ρ'⟩ := OrderedMatrixRank.nonempty_associated_structure w.r
  have L := contract2 (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [RankRealization.rel_U_K_eq_one]
  obtain ⟨W⟩ := nonempty_interval_dimension_model _ _ _ L.le' (hfin _ _)
  obtain ⟨S', hSSub, _, _, U, hU, hS'⟩ := exists_comparable_left_generated W m h hS
  obtain ⟨T', hTSub, _, _, U', hU', hT'⟩ := exists_comparable_right_generated W m h hT
  rw [L.mass_eq (L.vectorTimesRow hSSub hTSub), L.mass_eq hSSub, L.mass_eq hTSub, dim_product_of_coordinate_families W hU hU' hS' hT']

theorem imported_chain_of_disjoint_realizations (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m : StepRealization ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (ProductExtension r I I')) : DisjointDimensionProduct PartitionPath.ImportedChain m.F :=
  fun I I' hd => dim_mul_of_basicGenerated _ _ (dim_product_of_disjoint_supports h m hd (w I I' hd).some)

end AuxiliaryTheory.PlanarValuation
