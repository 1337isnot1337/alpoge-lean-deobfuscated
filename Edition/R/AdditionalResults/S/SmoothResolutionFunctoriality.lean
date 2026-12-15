/- Reading edition
Defines compatibility of resolution sequences with arbitrary smooth morphisms and derives
compatibility for smooth morphisms of specified relative dimension.
-/

import Mathlib
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def SmoothResolutionCompatibility (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → isPullbackAfterOmittingEmptyCenters φ (R k X' f') (R k X f)

def ExistsSmoothFunctorialResolution : Prop :=
  ∃ R : ResolutionRule.{u},
    isStrongResolution R ∧ SmoothResolutionCompatibility R ∧ isFieldExtensionCompatible R

theorem fixed_dim_compat_of_smooth_compat
    {R : ResolutionRule.{u}} (h : SmoothResolutionCompatibility R) :
    isSmoothFunctorial R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem exists_fixed_dim_of_smooth_resolution
    (h : ExistsSmoothFunctorialResolution.{u}) :
    existsFunctorialResolution.{u} := by
  obtain ⟨R, hres, hSmoothCompat, hField⟩ := h
  exact ⟨R, hres, fixed_dim_compat_of_smooth_compat hSmoothCompat, hField⟩

end SchemeGeometry

end
