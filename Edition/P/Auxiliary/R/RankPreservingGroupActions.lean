/- Reading edition
Shows rank-preserving isomorphisms induce isometries of filtrations respecting addition,
scaling and inner products, and packages rank-preserving group actions into multiplicative
actions on filtrations with pullback along homomorphisms.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M N P : FiniteRankModel.{u} R}
open MetricCone
section DimensionPreservingMaps
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A)
@[simp] theorem isoTransfer_step (x : M.F) (a : ℝ) : (mapFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_isoTransfer : Isometry (mapFiltration φ h) := .of_dist_eq (Filtration2.dist_map_of_preserves_inf _ _ _ φ.app_inf)
theorem isoTransfer_add (x y : M.F) : mapFiltration φ h (x ⊞₂ y) = mapFiltration φ h x ⊞₂ mapFiltration φ h y :=
  Filtration2.map_box _ _ _ φ.app_inf x y
theorem isoTransfer_smul (t : ℝ≥0) (x : M.F) : mapFiltration φ h (t • x) = t • mapFiltration φ h x := Filtration2.map_smul2 _ _ _ t x
theorem isoTransfer_zero : mapFiltration φ h 0 = 0 := Filtration2.map_zero3 _ _ _
theorem inner_isoTransfer (x y : M.F) : pairing2 (mapFiltration φ h x) (mapFiltration φ h y) = pairing2 x y := Filtration2.inner_map _ _ _ φ.app_inf x y
theorem isoTransfer_preserves_total (x : M.F) : (mapFiltration φ h x).extendedGroupLaw = x.extendedGroupLaw := Filtration2.distribution_map _ _ _ x
theorem isoTransfer_truncate (A : ℝ≥0) (x : M.F) : mapFiltration φ h (x.truncate2 A) = (mapFiltration φ h x).truncate2 A := Filtration2.map_truncate _ _ _ A x
theorem isoTransfer_equiv {x x' : M.F} (e : Filtration2.IsOpposite x x') : Filtration2.IsOpposite (mapFiltration φ h x) (mapFiltration φ h x') :=
  e.map2 _ _ _ ((isometry_isoTransfer φ h).dist_eq x x')
end DimensionPreservingMaps

structure GroupAction2 (G : Type) [Group G] (M : FiniteRankModel.{u} R) extends SubmoduleModel.GroupAction2 G M.toSubmoduleModel where
  size2 : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((hom g).app ι S) = FiniteRankModel.size2 S
namespace GroupAction2
variable {G : Type} [Group G] (a : GroupAction2 G M)
theorem hom_preserves_rank (g : G) : PreservesDim (a.hom g) := a.size2 g
def toFiltration3 (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.size2 g Unit) x
@[simp] theorem toFiltration_step (g : G) (x : M.F) (c : ℝ) : (a.toFiltration3 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem act_one (x : M.F) : a.toFiltration3 1 x = x := Filtration2.ext (funext fun _ => a.one Unit _)
theorem act_mul (g h : G) (x : M.F) : a.toFiltration3 (g * h) x = a.toFiltration3 g (a.toFiltration3 h x) :=
  Filtration2.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def toMulAction2 : MulAction G M.F where
  smul := a.toFiltration3
  one_smul := a.act_one
  mul_smul := a.act_mul
theorem transfer_add_of_inner_eq (g : G) (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y
theorem transfer_zero (g : G) : a.toFiltration3 g 0 = 0 := isoTransfer_zero _ _
def comap2 {H : Type} [Group H] (f : H →* G) : GroupAction2 H M := ⟨a.toGroupAction2.comap2 f, fun h => a.size2 (f h)⟩
@[simp] theorem comap_act {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.comap2 f).toFiltration3 h x = a.toFiltration3 (f h) x := rfl
end GroupAction2
end FiniteRankModel

end AuxiliaryTheory
