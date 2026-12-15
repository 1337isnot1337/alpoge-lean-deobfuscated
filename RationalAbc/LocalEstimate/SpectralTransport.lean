import RationalAbc.LocalEstimate.SpectralCells
import RationalAbc.LocalEstimate.GridInputs
import RationalAbc.LocalEstimate.SlotExpansion
import RationalAbc.LocalEstimate.JointCells
import RationalAbc.LocalEstimate.FiltrationCuts
import RationalAbc.LocalEstimate.TraceModel
import Mathlib.Algebra.Order.Group.End
/-!
# The actions behind the spectral calculus

This file supplies the action of a unit, the action of a
length-preserving map, and symmetry of mutual cancellation.
The two actions play different roles. A unit moves a filtration
within a single space. A map may change the ambient space.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel RationalAbcReading.Lifts.MetricCone
open scoped RationalAbcReading.Lifts.MetricCone

variable {K : Type} [Field K] {M N : ValuedSpace.{0} K}

-- Archive P.M75375:28–29. Preserve the sum and zero.
theorem ValuedSpace.mapUnitFiltration_isOpposite
    (Φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ A : M.Sub Unit, ValuedSpace.subspaceLength (M := N) (Φ.app Unit A) = ValuedSpace.subspaceLength A)
    {x y : M.UnitFiltration} (e : LatticeFiltration.IsOpposite x y) :
    LatticeFiltration.IsOpposite (ValuedSpace.mapUnitFiltration Φ h x) (ValuedSpace.mapUnitFiltration Φ h y) := by
  unfold LatticeFiltration.IsOpposite at e ⊢
  let F := ValuedSpace.mapUnitFiltration Φ h
  have add : F (x ⊞₂ y) = F x ⊞₂ F y := LatticeFiltration.mapPreserving_box _ _ _ Φ.app_inf x y
  have zero : F 0 = 0 := LatticeFiltration.mapPreserving_zero _ _ _
  exact add.symm.trans ((congrArg F e).trans zero)

-- Archive P.M58294:17–22.
namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L] {x x' n n' : LatticeFiltration L}

theorem IsOpposite.reverse_cancellation (hx : IsOpposite x x') (hn : IsOpposite n n')
    (h : CancelsOnSteps n n' x) (h' : CancelsOnSteps n n' x') :
    CancelsOnSteps x x' n ∧ CancelsOnSteps x x' n' := by
  rw [hn.cancelsOnSteps_iff, coneInner_comm x, coneInner_comm x] at h
  rw [hn.cancelsOnSteps_iff, coneInner_comm x', coneInner_comm x'] at h'
  rw [hx.cancelsOnSteps_iff, hx.cancelsOnSteps_iff]
  constructor <;> linarith [hx.coneInner_sum_nonpos n, hx.coneInner_sum_nonpos n']
end LatticeFiltration

namespace Coordinates

-- The extensionality principle from the @[ext] attribute on archive
-- P.M39365:219. ThresholdBlocks declared the same three fields.
theorem OppositePair.ext {x y : OppositePair M} (up : x.up = y.up) (down : x.down = y.down) :
    x = y := by
  cases x with
  | mk a b _ =>
    cases y with
    | mk c d _ =>
      change a = c at up
      change b = d at down
      cases up
      cases down
      rfl

namespace GaussianGrid

-- Archive P.M41338:50,73. The upper space includes the endpoint.
theorem Stabilizes.zero (S : M.Sub Unit) : Stabilizes 0 S := (Sub.mapEnd_zero S).trans_le bot_le

def IntegerResolution.atLeast (G : IntegerResolution M) (i : ℤ) : M.Sub Unit :=
  ⨆ l ≥ i, operatorImage (G.π l)

-- Archive P.M94311:20–29,117,121–128,143–146.
def valuePreservingAutos (L : Type*) [CompleteValuedLattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance {L : Type*} [CompleteValuedLattice L] : MulAction (valuePreservingAutos L) (LatticeFiltration L) where
  smul e x := LatticeFiltration.mapPreserving ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev SpectralOperator (M : ValuedSpace.{0} K) := M.toSubmoduleModel.endomorphismAlgebra

def unitAction : (SpectralOperator M)ˣ →* valuePreservingAutos (M.Sub Unit) where
  toFun u := ⟨{ toFun := Sub.mapEnd u.1, invFun := Sub.mapEnd u⁻¹.1
                left_inv := Sub.mapEnd_inv_after_unit u, right_inv := Sub.mapEnd_unit_after_inv u
                map_rel_iff' := fun {a b} => ⟨fun h => (Sub.mapEnd_inv_after_unit u a).ge.trans
                  ((Sub.mapEnd_mono u⁻¹.1 h).trans (Sub.mapEnd_inv_after_unit u b).le), Sub.mapEnd_mono _⟩ },
    length_mapEnd_unit u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext Sub.mapEnd_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (Sub.mapEnd_mul u.1 v.1)))

theorem app_mapEnd (Φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (φ : SpectralOperator M) (S : M.Sub Unit) :
    Φ.app Unit (S.mapEnd φ) = (Φ.app Unit S).mapEnd (SlotTransport.operators Φ φ) :=
  Φ.exists_endomorphismAlgebraHom.choose_spec.2.1 φ Unit S

abbrev mapHalf {Φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ValuedSpace.PreservesLength Φ) (x : M.UnitFiltration) : N.UnitFiltration :=
  ValuedSpace.mapUnitFiltration Φ (h Unit) x

end GaussianGrid
end Coordinates
end RationalAbcReading.LocalGeometry.LinearSystems
