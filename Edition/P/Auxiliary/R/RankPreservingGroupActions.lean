/- Reading edition
A morphism preserving dimensions on Unit induces a filtration isometry preserving addition,
scaling, pairing, marginal measure, truncation and opposite pairs. Defines dimension-preserving
group actions on finite-rank models, their filtration actions and pullbacks.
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
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, relativeDimension (M := N) (φ.app Unit A) = relativeDimension A)
@[simp] theorem mapFiltration_step (x : M.F) (a : ℝ) : (mapFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem mapFiltration_isometry : Isometry (mapFiltration φ h) := .of_dist_eq (Filtration2.dist_map_of_preserves_inf _ _ _ φ.app_inf)
theorem mapFiltration_add (x y : M.F) : mapFiltration φ h (x ⊞₂ y) = mapFiltration φ h x ⊞₂ mapFiltration φ h y :=
  Filtration2.map_box _ _ _ φ.app_inf x y
theorem mapFiltration_smul (t : ℝ≥0) (x : M.F) : mapFiltration φ h (t • x) = t • mapFiltration φ h x := Filtration2.map_smul2 _ _ _ t x
theorem mapFiltration_zero : mapFiltration φ h 0 = 0 := Filtration2.map_zero3 _ _ _
theorem inner_mapFiltration (x y : M.F) : pairing2 (mapFiltration φ h x) (mapFiltration φ h y) = pairing2 x y := Filtration2.inner_map _ _ _ φ.app_inf x y
theorem marginalMeasure_mapFiltration (x : M.F) : (mapFiltration φ h x).marginalMeasure = x.marginalMeasure := Filtration2.distribution_map _ _ _ x
theorem mapFiltration_truncate (A : ℝ≥0) (x : M.F) : mapFiltration φ h (x.truncate2 A) = (mapFiltration φ h x).truncate2 A := Filtration2.map_truncate _ _ _ A x
theorem mapFiltration_isOpposite {x x' : M.F} (e : Filtration2.IsOpposite x x') : Filtration2.IsOpposite (mapFiltration φ h x) (mapFiltration φ h x') :=
  e.map2 _ _ _ ((mapFiltration_isometry φ h).dist_eq x x')
end DimensionPreservingMaps

structure GroupAction2 (G : Type) [Group G] (M : FiniteRankModel.{u} R) extends SubmoduleModel.GroupAction2 G M.toSubmoduleModel where
  preservesDimension : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.relativeDimension (M := M) ((hom g).app ι S) = FiniteRankModel.relativeDimension S
namespace GroupAction2
variable {G : Type} [Group G] (a : GroupAction2 G M)
theorem hom_preserves_rank (g : G) : PreservesDim (a.hom g) := a.preservesDimension g
def actOnFiltration (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.preservesDimension g Unit) x
@[simp] theorem actOnFiltration_step (g : G) (x : M.F) (c : ℝ) : (a.actOnFiltration g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem act_one (x : M.F) : a.actOnFiltration 1 x = x := Filtration2.ext (funext fun _ => a.one Unit _)
theorem act_mul (g h : G) (x : M.F) : a.actOnFiltration (g * h) x = a.actOnFiltration g (a.actOnFiltration h x) :=
  Filtration2.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def toMulAction2 : MulAction G M.F where
  smul := a.actOnFiltration
  one_smul := a.act_one
  mul_smul := a.act_mul
theorem act_add (g : G) (x y : M.F) : a.actOnFiltration g (x ⊞₂ y) = a.actOnFiltration g x ⊞₂ a.actOnFiltration g y := mapFiltration_add _ _ x y
theorem transfer_zero (g : G) : a.actOnFiltration g 0 = 0 := mapFiltration_zero _ _
def comap2 {H : Type} [Group H] (f : H →* G) : GroupAction2 H M := ⟨a.toGroupAction2.comap2 f, fun h => a.preservesDimension (f h)⟩
@[simp] theorem comap_act {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.comap2 f).actOnFiltration h x = a.actOnFiltration (f h) x := rfl
end GroupAction2
end FiniteRankModel

end AuxiliaryTheory
