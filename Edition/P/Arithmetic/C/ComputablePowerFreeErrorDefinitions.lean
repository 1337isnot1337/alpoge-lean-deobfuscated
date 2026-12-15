/- Reading edition
Defines a uniform power-free counting error bound, derives its parameters from a form
height function and states computability requirements for the resulting constants.
-/

module
public import P.Arithmetic.H.HomogeneousRadicalBoundDefinitions
public import P.Arithmetic.C.ConditionalPowerFreeErrorDefinitions
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions
public import P.Arithmetic.E.ExplicitPowerFreeSieveConstants
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def UniformPowerFreeCountError (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - windowExponent f.natDegree (A f.natDegree) / 2)

def powerFreeHeightParameter (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def powerFreeErrorConstant (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  combinedPowerFreeConstant polynomialCountConstant sieveErrorConstant r H k (powerFreeHeightParameter T r)

def SieveErrorConstantComputable : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => sieveErrorConstant x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def PolynomialCountConstantComputable : Prop := Computable fun x : ℕ × ℕ × ℕ => polynomialCountConstant x.1 x.2.1 x.2.2

def PowerFreeErrorConstantComputable : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => powerFreeErrorConstant T x.1 x.2.1 x.2.2

def DerivedHeightParametersComputable : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (uniformRadicalExponent T) ∧ Computable (powerFreeHeightParameter T)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
