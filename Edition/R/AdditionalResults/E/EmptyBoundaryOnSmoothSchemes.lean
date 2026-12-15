/- Reading edition
Shows that the empty boundary has normal crossings at every point of a smooth scheme over
a field and hence has simple normal crossings.
-/

import Mathlib
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem normal_crossings_at_nil_of_smooth {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    HasNormalCrossingsAt p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := exists_affine_jacobian_chart p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem simple_normal_crossings_nil_of_smooth {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsSimpleNormalCrossings p ([] : List X.IdealSheafData) := by
  rw [simple_normal_crossings_iff]
  refine ⟨?_, fun x => normal_crossings_at_nil_of_smooth p x⟩
  intro D hD
  simp at hD

end SchemeGeometry
