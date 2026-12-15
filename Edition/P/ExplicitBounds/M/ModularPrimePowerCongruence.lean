/- Reading edition
Converts an integer congruence involving a prime power multiple into an identity in the
modular residue ring for any higher exponent.
-/

import P.ExplicitBounds.C.CoreHypothesisConstruction
import P.ExplicitBounds.P.PrimeFrameAssembly
import P.ExplicitBounds.E.ExistenceOfStageRepresentatives
import P.ExplicitBounds.M.ModularShearNondegeneracyAndInvariance
import P.ExplicitBounds.L.LiftedStageAtomValidity
import P.ExplicitBounds.R.RuleExpressionListBounds

namespace ArithBounds.InfiniteDepthScaling

theorem zmod_pow_mul_eq_of_modeq {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ArithBounds.InfiniteDepthScaling
