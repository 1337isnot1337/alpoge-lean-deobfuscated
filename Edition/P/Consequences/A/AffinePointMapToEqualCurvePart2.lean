/- Reading edition
Transports the affine point homomorphism along an equality of Weierstrass curves and
verifies its coordinate formula and injectivity.
-/

module
public import P.Consequences.A.AffinePointMapAddMonoidHomPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def mapAffinePointTo (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact mapAffinePointHom f

theorem map_affine_point_to_some (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), mapAffinePointTo f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem map_affine_point_to_injective (h : W.map f = W') : Function.Injective (mapAffinePointTo f h) := by
  subst h
  exact mapAffinePoint_injective f

end ArithmeticResults
