/- Reading edition
Shows that componentwise maps which eventually preserve dimension respect both order and
equality of submodule classes in ultralimits.
-/

module

public import P.Auxiliary.M.MeasuredSystemUltraproducts
public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.SystemUltralimits
universe u
open FiniteRankModel
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteRankModel.{u} R} {N N' : FiniteRankModel.{u} R}
  (U : UltraLimit 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem class_map_le_of_preservesDim (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.weightLevelSet S ≤ U.weightLevelSet T) :
    U'.weightLevelSet (fun i => (φ i).app ι (S i)) ≤ U'.weightLevelSet fun i => (φ i).app ι (T i) :=
  (U'.latticeUltraproduct ι).class_le_iff_tendsto_rel_zero.2 <| ((U.latticeUltraproduct ι).class_le_iff_tendsto_rel_zero.1 l).congr' <|
    h.mono fun i hi => (hi.latticeRel_eq (S i) (T i)).symm

theorem class_map_eq_of_preservesDim (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.weightLevelSet S = U.weightLevelSet T) :
    U'.weightLevelSet (fun i => (φ i).app ι (S i)) = U'.weightLevelSet fun i => (φ i).app ι (T i) :=
  le_antisymm (class_map_le_of_preservesDim U U' h e.le) (class_map_le_of_preservesDim U U' h e.ge)

end AuxiliaryTheory.SystemUltralimits
