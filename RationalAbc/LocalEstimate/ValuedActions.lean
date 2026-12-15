import RationalAbc.LocalEstimate.ValuedSubspaces
import RationalAbc.LocalEstimate.FiltrationIdentities
import RationalAbc.LocalEstimate.RelativeImages

/-!
# Transport of filtrations by length-preserving actions

Archive P.M75375 and P.M55099. A homomorphism preserving length
at arity Unit maps filtrations step by step. It preserves the metric,
the law and the cone operations. Length preservation at Unit suffices
to induce the filtration action. The archive's stronger `LengthAction`
requires preservation at every finite arity, and pulling it back
along a group homomorphism retains that stronger property.

At a threshold with no point mass, the two opposite steps form a
complementary pair. The last theorem follows the source route via
a projector. P.M09775:19–21 obtains it from the general complement
theorem of P.M17602:36 and the projector lemma of P.M19394:87.
-/

noncomputable section
open Filter Topology MeasureTheory RationalAbcReading.Lifts
open scoped NNReal ENNReal BigOperators
universe u
namespace RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace
open RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace (mapUnitFiltration subspaceLength PreservesLength)
section
variable {R : Type} [CommRing R] {M N P : ValuedSpace.{u} R}
open MetricCone
section Transport
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, subspaceLength (M := N) (φ.app Unit A) = subspaceLength A)
@[simp] theorem step_mapUnitFiltration (x : M.UnitFiltration) (a : ℝ) : (mapUnitFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_mapUnitFiltration : Isometry (mapUnitFiltration φ h) := .of_dist_eq (LatticeFiltration.dist_mapPreserving _ _ _ φ.app_inf)
theorem mapUnitFiltration_box (x y : M.UnitFiltration) : mapUnitFiltration φ h (x ⊞₂ y) = mapUnitFiltration φ h x ⊞₂ mapUnitFiltration φ h y :=
  LatticeFiltration.mapPreserving_box _ _ _ φ.app_inf x y
theorem mapUnitFiltration_smul (t : ℝ≥0) (x : M.UnitFiltration) : mapUnitFiltration φ h (t • x) = t • mapUnitFiltration φ h x := LatticeFiltration.mapPreserving_smul _ _ _ t x
theorem mapUnitFiltration_zero : mapUnitFiltration φ h 0 = 0 := LatticeFiltration.mapPreserving_zero _ _ _
theorem coneInner_mapUnitFiltration (x y : M.UnitFiltration) : coneInner (mapUnitFiltration φ h x) (mapUnitFiltration φ h y) = coneInner x y := LatticeFiltration.coneInner_mapPreserving _ _ _ φ.app_inf x y
theorem distribution_mapUnitFiltration (x : M.UnitFiltration) : (mapUnitFiltration φ h x).distribution = x.distribution := LatticeFiltration.distribution_mapPreserving _ _ _ x
theorem mapUnitFiltration_truncate (A : ℝ≥0) (x : M.UnitFiltration) : mapUnitFiltration φ h (x.truncate A) = (mapUnitFiltration φ h x).truncate A := LatticeFiltration.map_truncate _ _ _ A x
theorem opposite_mapUnitFiltration {x x' : M.UnitFiltration} (e : LatticeFiltration.IsOpposite x x') : LatticeFiltration.IsOpposite (mapUnitFiltration φ h x) (mapUnitFiltration φ h x') :=
  e.mapPreserving _ _ _ ((isometry_mapUnitFiltration φ h).dist_eq x x')
end Transport

structure LengthAction (G : Type) [Group G] (M : ValuedSpace.{u} R) extends SubmoduleModel.GroupAction G M.toSubmoduleModel where
  length : ∀ g ι [Fintype ι] (S : M.Sub ι), ValuedSpace.subspaceLength (M := M) ((hom g).app ι S) = ValuedSpace.subspaceLength S
namespace LengthAction
variable {G : Type} [Group G] (a : LengthAction G M)
theorem preservesLength (g : G) : PreservesLength (a.hom g) := a.length g
def act (g : G) (x : M.UnitFiltration) : M.UnitFiltration := mapUnitFiltration (a.hom g) (a.length g Unit) x
@[simp] theorem step_act (g : G) (x : M.UnitFiltration) (c : ℝ) : (a.act g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem one_act (x : M.UnitFiltration) : a.act 1 x = x := LatticeFiltration.ext (funext fun _ => a.one Unit _)
theorem mul_act (g h : G) (x : M.UnitFiltration) : a.act (g * h) x = a.act g (a.act h x) :=
  LatticeFiltration.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def mulAction : MulAction G M.UnitFiltration where
  smul := a.act
  one_smul := a.one_act
  mul_smul := a.mul_act
theorem act_box (g : G) (x y : M.UnitFiltration) : a.act g (x ⊞₂ y) = a.act g x ⊞₂ a.act g y := mapUnitFiltration_box _ _ x y
theorem act_zero (g : G) : a.act g 0 = 0 := mapUnitFiltration_zero _ _
def pullback {H : Type} [Group H] (f : H →* G) : LengthAction H M := ⟨a.toGroupAction.comap2 f, fun h => a.length (f h)⟩
@[simp] theorem pullback_act {H : Type} [Group H] (f : H →* G) (h : H) (x : M.UnitFiltration) :
    (a.pullback f).act h x = a.act (f h) x := rfl
end LengthAction
end

section
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R}

theorem isCompl_opposite_steps {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') {a : ℝ} (ha : x.distribution {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := SubmoduleModel.exists_projector_of_isCompl (h.isCompl_of_no_atom ha)
  rw [← h₁, ← h₂]
  exact SubmoduleModel.Sub.isCompl_mapEnd_idempotent he
end

end RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace
end
