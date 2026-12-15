/- Reading edition
Formulates a uniform zero-free half-plane for pole-cancelled Dedekind zeta functions and a
polynomial bound for primes realizing prescribed arithmetic Frobenius elements.
-/

import Mathlib

set_option autoImplicit false
namespace AnalyticNumberTheoryHypotheses
open NumberField

def UniformDedekindZetaZeroFreeRegion : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0
def BoundedFrobeniusPrime : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ 24
structure OrthogonalToBoth : Prop where
  finite_coord_valuations_below_one : UniformDedekindZetaZeroFreeRegion
  ch : BoundedFrobeniusPrime

end AnalyticNumberTheoryHypotheses
