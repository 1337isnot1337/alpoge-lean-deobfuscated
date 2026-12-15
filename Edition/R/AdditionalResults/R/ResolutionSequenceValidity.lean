/- Reading edition
Defines validity for a blowup sequence using smoothness, properness, behavior over the
smooth locus and conditions over its complement, then characterizes algorithm validity
pointwise.
-/

import Mathlib
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers
import R.AdditionalResults.S.SmoothResolutionFunctoriality

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def IsResolutionSequence (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : BlowupSequence2 X) : Prop :=
  AlgebraicGeometry.Smooth (s.finalMap ≫ f) ∧
  AlgebraicGeometry.IsProper s.finalMap ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.finalMap f.smoothLocus) ∧
  Dense (s.finalMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.centersSupportedOver ((nonSmoothLocus f : TopologicalSpace.Closeds X) : Set X) ∧
  hasSimpleNormalCrossings (preimageVanishingIdeal s.finalMap (nonSmoothLocus f))

theorem valid_iff_forall_is_resolution_sequence (R : ResolutionRule.{u}) :
    isStrongResolution R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        IsResolutionSequence k X f (R k X f) :=
  Iff.rfl

end SchemeGeometry

end
