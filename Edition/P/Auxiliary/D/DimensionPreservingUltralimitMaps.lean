/- Reading edition
Shows that eventually dimension-preserving homomorphisms between ultralimit families
preserve dimensions, order and equality of the induced weight level sets in the
ultralimit.
-/

module

public import P.Auxiliary.U.UltraproductsOfDimensionTheories
public import P.Auxiliary.D.DimensionTheoryConstructions

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.Ultralimit2
universe u
open FiniteRankModel
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteRankModel.{u} R}
  {N N' : FiniteRankModel.{u} R}
  (U : UltraLimit 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem dim_weightLevelSet_map_eq (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) (S : ∀ i, (M i).Sub ι) :
    size2 (U'.weightLevelSet fun i => (φ i).app ι (S i)) = size2 (U.weightLevelSet S) := by
  rw [U'.measure_class_eq_ultralimit, U.measure_class_eq_ultralimit]
  exact ultrafilterLimit_congr (h.mono fun i hi => hi ι (S i))

theorem class_map_le_of_preservesDim (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.weightLevelSet S ≤ U.weightLevelSet T) :
    U'.weightLevelSet (fun i => (φ i).app ι (S i)) ≤ U'.weightLevelSet fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (dim_strictMono hlt).ne ?_
  rw [← U'.class_inf, dim_weightLevelSet_map_eq U U' h, ← inf_eq_left.2 l, ← U.class_inf, ← dim_weightLevelSet_map_eq U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem class_map_eq_of_preservesDim (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.weightLevelSet S = U.weightLevelSet T) :
    U'.weightLevelSet (fun i => (φ i).app ι (S i)) = U'.weightLevelSet fun i => (φ i).app ι (T i) :=
  le_antisymm (class_map_le_of_preservesDim U U' h e.le) (class_map_le_of_preservesDim U U' h e.ge)

end AuxiliaryTheory.Ultralimit2
