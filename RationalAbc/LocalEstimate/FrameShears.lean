import RationalAbc.LocalEstimate.WordMotion

/-!
# Shears from an equivariant block action

Archive P.M30832:81–85 supplies a length-preserving action and equivariance
of the assigned filtrations on admissible submodules. From just those two
fields we construct the shear data used by WordMotion. The geometric
extension to a larger space at P.M30832:86–88 is unused here.

At coordinate 0 the shear takes e₀ to e₀ + u with the zeroth component
of u erased. It fixes the complementary hyperplane pointwise. Equivariance
therefore determines both halves of the moved pair. Transport of spectral
evaluation along the action then gives the conjugation at −1.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SlotTransport BlockSubmodule

-- P.M07926:149–156 and P.M60767:18. Only finitely many basis vectors move.
def finiteBasisChanges (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _

abbrev BlockFrame (p m : ℕ) := finiteBasisChanges (ZMod (p ^ (m + 1)))

namespace BlockFrame
variable {p m : ℕ}

def image (g : BlockFrame p m) (N : BlockSubmodule p m) : BlockSubmodule p m :=
  N.map g.1.toLinearMap

-- P.M92575:23–40. Erasing the selected coordinate makes the inverse
-- another shear, obtained by negating the vector.
def shearMap (a : ℕ) (u : BlockVector p m) :
    BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem shearMap_apply (a : ℕ) (u v : BlockVector p m) :
    shearMap a u v = v + v a • u.erase a := rfl
theorem shearMap_inverse (a : ℕ) (u v : BlockVector p m) :
    shearMap a (-u) (shearMap a u v) = v := by simp [shearMap_apply]

def shear (a : ℕ) (u : BlockVector p m) : BlockFrame p m :=
  ⟨{ shearMap a u with
      invFun := shearMap a (-u), left_inv := shearMap_inverse a u,
      right_inv := fun v => by simpa using shearMap_inverse a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change shearMap a u _ = _
      simp [shearMap_apply, Finsupp.single_eq_of_ne hl.ne]⟩

theorem shear_apply (a : ℕ) (u v : BlockVector p m) :
    (shear a u).1 v = v + v a • u.erase a := rfl

theorem shear_add (a : ℕ) (u u' : BlockVector p m) :
    shear a (u + u') = shear a u * shear a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (shear a u).1 ((shear a u').1 v)
  simp only [shear_apply, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.erase_same, _root_.smul_zero, add_zero]
  abel

theorem shear_zero (a : ℕ) : shear a (0 : BlockVector p m) = 1 :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [shear_apply])

-- P.M90351:39–44. No finiteness hypothesis on the hyperplane is needed.
theorem shear_hyperplane (a : ℕ) (u : BlockVector p m) :
    image (shear a u) (hyperplane p m a) = hyperplane p m a := by
  have fix : ∀ v ∈ hyperplane p m a, (shear a u).1 v = v := fun v hv => by
    rw [shear_apply, BlockSupport.mem_hyperplane.1 hv, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hv => ⟨v, hv, fix v hv⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (fix v hv).symm ▸ hv

end BlockFrame

namespace BlockLaws
variable {p m : ℕ} [Fact p.Prime] {κ : ℝ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {Z : BlockSubmodule p m → Ω.UnitFiltration}
  (X : BlockLaws m κ Z)

/-- P.M30832:82,85 on the fixed assignment Z. -/
structure FrameAction {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    (Z : BlockSubmodule p m → Ω.UnitFiltration) where
  act : LengthAction (BlockFrame p m) Ω
  equivariant : ∀ g N, Admissible N → act.act g (Z N) = Z (BlockFrame.image g N)

namespace FrameAction
open BlockFrame
variable (A : FrameAction Z)

/-- The upper line moves by a shear while the lower hyperplane stays
fixed. Here P.M92575:242–252 starts from the untwisted pair. -/
theorem move_pair (z : ZMod (p ^ (m + 1))) :
    SlotTransport.pair (A.act.preservesLength (shear 0 (z • basisVector 1))) (X.twistedPair 0) =
      X.twistedPair z := by
  apply OppositePair.ext
  · let g := shear 0 (z • (basisVector 1 : BlockVector p m))
    change A.act.act g (Z (.span _ {basisVector 0 + ((0 : ZMod (p ^ (m + 1))) •
      (basisVector 1 : BlockVector p m)).erase 0})) =
      Z (.span _ {basisVector 0 + (z • (basisVector 1 : BlockVector p m)).erase 0})
    rw [A.equivariant g _ (.inl (Submodule.fg_span_singleton _)),
      image, Submodule.map_span, Set.image_singleton]
    simp [g, shear_apply, basisVector]
  · exact (A.equivariant _ _ (.inr (tail_hyperplane p m 0))).trans
      (congrArg Z (shear_hyperplane 0 (z • basisVector 1)))

/-- P.M92575:52–54 and P.M90351:78–83. The action conjugates the whole
torus. Only its value at −1 enters the signed digit. -/
theorem conjugate_torus (D : ℕ) (z : ZMod (p ^ (m + 1))) (t : (PrimeFieldClosure p)ˣ) :
    lengthActionHom A.act (shear 0 (z • basisVector 1)) *
      unitAction ((spectralCharacters Ω).torus (X.twistedPair 0) p D t) *
      lengthActionHom A.act (shear 0 (-(z • basisVector 1))) =
      unitAction ((spectralCharacters Ω).torus (X.twistedPair z) p D t) := by
  rw [lengthActionHom_mul_unitAction,
    torus_map (spectralCharacters Ω) (spectralCharacters Ω)
      (spectralCompatible (A.act.preservesLength (shear 0 (z • basisVector 1)))),
    move_pair X A, mul_assoc, ← map_mul, ← shear_add, add_neg_cancel, shear_zero, map_one, mul_one]

def toBlockShears : X.BlockShears where
  shear u := lengthActionHom A.act (shear 0 u)
  add u v := by rw [shear_add, map_mul]
  line z := congrArg OppositePair.up (move_pair X A z)
  sign D z := conjugate_torus X A D z (-1)

end FrameAction
end BlockLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
