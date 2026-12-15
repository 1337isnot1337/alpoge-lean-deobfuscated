/- Reading edition
Proves that an endomorphism preserving a symmetric positive definite integral form and
congruent to the identity modulo 3 must be the identity, by a positivity argument on the
form.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L

theorem hCombined3 : IntegralScalingHeightBound := fun A _ B ρ s p i h => by
  have nn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases e : x = 0
    · simp [e]
    · exact (p x e).le
  have k : ∀ (n : ℕ) x, B x x < n → ρ x = x := fun n => by
    induction n with
    | zero => exact fun x a => absurd (nn x) (by simpa using a)
    | succ n ih =>
      intro x a
      obtain ⟨y, e⟩ := h x
      by_cases z : y = 0
      · rwa [z, smul_zero, sub_eq_zero] at e
      have e1 := congrArg (fun t => B t t) e
      have e2 := nn (ρ x + x)
      have hCongr := congrArg (fun t => B t y) e
      have hRefl := i x x
      have hPyz := p y z
      have hSRho := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 hCongr a
      have hIxy := i x y
      rw [ih y (by omega)] at hIxy
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end PureShimura2.LinearGroup
