/- Reading edition
Under PartitionFiltrationModel r and ProductExtension r I I' for disjoint I, I', proves
relativeDimension products via UnitIntervalModel and lifts to DisjointDimensionProduct.
-/

module

public import P.Auxiliary.P.PartitionPathGaussianFiltrations
public import P.Auxiliary.B.BasicGeneratedSubmoduleSystems
import P.Auxiliary.P.ProductRankCoordinateComparisons

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

open ProductRank in
theorem dim_product_of_disjoint_supports (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m :
    StepRealization ρ) {I I' : Finset BinaryIndex} (hd : Disjoint I I')
    (w : ProductExtension r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : BasicGenerated (supportedSteps PartitionPath.IsPosAdapted m.F I) ι S) (hT : BasicGenerated
        (supportedSteps PartitionPath.IsPosAdapted m.F I') κ T) :
    FiniteRankModel.relativeDimension (M := m.W.N) (S.submoduleProduct T) = FiniteRankModel.relativeDimension S * FiniteRankModel.relativeDimension T := by
  obtain ⟨ρ'⟩ := w.r.nonempty_realization
  obtain ⟨W⟩ : Nonempty (UnitIntervalModel ρ' (w.A.pc PartitionPath.zeroPath, w.B.pc PartitionPath.zeroPath)
      (w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath)) :=
    nonempty_interval_dimension_model _ _ _ le_sup_right (by rw [ρ'.M.rel_sup_left, ρ'.rel_U_K_eq_ofReal_singletonRank]; exact ENNReal.ofReal_ne_top)
  have L := shared_interval_data_top_path ρ ρ'
  obtain ⟨S', hSEq, _, _, U, hU, hSUProp⟩ := exists_comparable_left_generated W m h hS
  obtain ⟨T', eT, _, _, U', hU', hTUProp⟩ := exists_comparable_right_generated W m h hT
  exact (L.mass_eq (L.comparable_product hSEq eT)).trans ((dim_product_of_coordinate_families W hU hU' hSUProp hTUProp).trans
    (congrArg₂ (· * ·) (L.mass_eq hSEq).symm (L.mass_eq eT).symm))

theorem disjoint_dim_product_of_product_extensions (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m : StepRealization ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (ProductExtension r I I')) : DisjointDimensionProduct PartitionPath.IsPosAdapted m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    dim_mul_of_basicGenerated _ _ (fun S T hS hT => dim_product_of_disjoint_supports h m hd w S T hS hT) S T hS hT

end AuxiliaryTheory.PlanarValuation
