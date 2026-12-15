/- Reading edition
Defines the statement that, for every p-adic lift, some root of unity of order prime to p
determines ring homomorphisms on all algebraic elements.
-/

import P.PureShimura.E.EtaleCoordinateFrameworkStatements

set_option autoImplicit false
namespace PureShimura2.extendLie
def rootOfUnityDeterminesAlgebraic : Prop := uniformOver fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), tailComplementSum p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end PureShimura2.extendLie
