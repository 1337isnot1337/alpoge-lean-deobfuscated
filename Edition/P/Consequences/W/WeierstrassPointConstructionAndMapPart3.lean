/- Reading edition
Defines a complex Weierstrass point from lattice coordinates with a zero fallback and
transports affine points along field homomorphisms.
-/

module
public import P.Consequences.P.PeriodMultipliersAndScalarGaloisActionPart3
public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def weierstrassPoint (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z) then
    .some _ _ h.2
  else 0

noncomputable def mapAffinePoint {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end ArithmeticResults
