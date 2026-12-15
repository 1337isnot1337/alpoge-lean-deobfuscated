/- Reading edition
States as propositions a numeric inequality with slack, submultiplicativity of the
coefficient ℓ¹ norm, and a bound on roots of complex monic polynomials by one plus the sum
of lower coefficient norms.
-/

module
public import P.Arithmetic.E.ExplicitConstantTower

@[expose] public section

open Polynomial

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

def NumericSlackInequality : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * quadraticDegreeBound2 b ^ s) * (2000 * quadraticDegreeBound2 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def L1NormSubmultiplicative : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def MonicRootBound : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end ArithmeticCore.UniformSelection.ExplicitInequalities2
