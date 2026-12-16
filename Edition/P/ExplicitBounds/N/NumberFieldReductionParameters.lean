/- Reading edition
Defines the log absolute norm logNorm2, idealLogRadical over distinct prime ideal
factors, quadraticTransform 4X/(1+X)^2, bezoutConstant, and heightThreshold3.
-/

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField

def logNorm2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def idealLogRadical {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def quadraticTransform {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def bezoutConstant (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def heightThreshold3 (d r : ℕ) : ℕ := 100 * (bezoutConstant d + (d + 1) * r ^ 4)

end ArithBounds.NumberFieldReduction2
