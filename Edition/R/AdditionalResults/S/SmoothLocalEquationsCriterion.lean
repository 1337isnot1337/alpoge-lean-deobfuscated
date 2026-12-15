/- Reading edition
Defines smooth local equations by requiring the kernel ideal near each image point to be
the pullback of the origin ideal along a smooth map to affine space.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def HasSmoothLocalEquations {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ affineSpaceProjection k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      restrictIdeal2 t.ker U = (coordinateSubspaceIdeal k c Finset.univ).comap q

theorem has_smooth_local_equations_iff {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    HasSmoothLocalEquations s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ affineSpaceProjection k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          restrictIdeal2 t.ker U = (coordinateSubspaceIdeal k c Finset.univ).comap q :=
  Iff.rfl

end SchemeGeometry

end
