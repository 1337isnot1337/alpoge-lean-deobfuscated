/- Reading edition
Defines the four iteration scales, repetition counts, propagated errors, and structures
recording the initial bounds, ambient scale assumptions, and chosen parameters.
-/

module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

def ninthRootIterationError (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure ScaleBounds6 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  hSymm : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  hEtaPos7 : 0 < η
  scaleEta_pos_le_one : η ≤ 1 / 10000
  hNBound5 : 2 ≤ n

def errorBound6 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def errorTerm16 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * errorBound6 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def hZeroMem2 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (errorTerm16 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def intermediateError (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o ε : ℝ) : ℝ :=
  C * (C * ε + ninthRootIterationError T) + C * r ^ 2 * errorBound6 N₀ κ T o + upperScale ^ (-A)

def hEqS (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o ε : ℝ) : ℝ := C * (intermediateError C A r N₀ κ upperScale T o ε + ninthRootIterationError T)

def finalError (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + ninthRootIterationError T) + C * r ^ 2 * errorBound6 N₀ κ T o + upperScale ^ (-A) + ninthRootIterationError T)

def finalBlockError (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * errorBound6 N₀ κ T o + ninthRootIterationError T + C / T + ninthRootIterationError T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def sizeBase (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def logTwoCeilMargin (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def squareSite2 (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + logTwoCeilMargin C + 10

def baseExponent5 (a : ℝ) : ℝ := max a 4 + 2

def scaleExponent4 (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def xFirst2 (a x : ℝ) : ℝ := x ^ baseExponent5 a

def xSecond3 (C A₁ a x : ℝ) : ℝ := xFirst2 a x ^ scaleExponent4 C A₁

def xThird3 (C A₁ a x : ℝ) : ℝ := xSecond3 C A₁ a x ^ scaleExponent4 C A₁

def xFinal2 (C A₁ a x : ℝ) : ℝ := xThird3 C A₁ a x ^ (30 * scaleExponent4 C A₁)

def inverseErrorCeilSquare (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def firstScaleCeilPower (a x : ℝ) : ℕ := ⌈xFirst2 a x ^ 25⌉₊

def thirdScaleCeilPower (C A₁ a x : ℝ) : ℕ := ⌈xThird3 C A₁ a x ^ (25 * C)⌉₊

def combinedScaleCeilSquare (C A₁ a x : ℝ) : ℕ := ⌈(10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C) ^ 2⌉₊

def totalScaleExponent (C A₁ a : ℝ) : ℝ := 200 * C * baseExponent5 a * (scaleExponent4 C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure IterationInputBounds (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  oneLeC : 1 ≤ C
  cpPos : 0 < cp
  thetaPos : 0 < ϑ
  twentyLeAOne : 20 ≤ A₁
  oneLeX : 1 ≤ x
  hEtaLower6 : x ^ (-a) ≤ η
  etaLe : η ≤ x ^ (-(4 : ℝ))
  hNBound5 : x ^ ϑ ≤ n
  scaled_linear_term_le_fourth_pow : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  mLeN : m ≤ n
  oneLeL : 1 ≤ L
  hLLe5 : (L : ℝ) ≤ x ^ a
  sideLower : n * Real.log x ^ 3 ≤ side
  hSideLe : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure AmbientScaleBounds (weight9 : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  hundred_le_T : x ^ weight9 ≤ T
  hPowLeH : T ^ weight9 ≤ h
  betaLogLe : weight9 * Real.log (h * T) ≤ B * Real.log x
  hLogBound18 : Real.log Y ≤ B * Real.log x
  oneLeY : 1 ≤ Y
  energyNonneg : 0 ≤ E
  energy_le_cube : E ≤ (n : ℝ) ^ 3
  hRhoLeIdx : ρ ≤ x ^ a
  oNonneg : 0 ≤ o
  scaled_neg_pow_le_neg_pow : o ≤ T ^ (-(7 / 10 : ℝ))
  hEpsNonneg3 : 0 ≤ ε
  epsBound : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  firstNonneg : 0 ≤ δ
  hULower8 : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  hULe6 : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure ParameterIdentities (C cp A₁ a x η : ℝ) (n m side : ℕ) (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ) : Prop where
  squareSiteEq : fixedBound = squareSite2 C cp
  hAEq11 : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  hNEq5 : N₀ = firstScaleCeilPower a x
  hKeyEq : κ = inverseErrorCeilSquare A₁ x
  nPrimeEq : N' = thirdScaleCeilPower C A₁ a x
  nDoublePrimeEq : N'' = combinedScaleCeilSquare C A₁ a x
  eq_eq : eq' = side - 4 * n
  hEOneEq : e₁ = eq' - logTwoCeilMargin C * n
  eqTwoEq : eq₂ = eq' - n
  eOnePrimeEq : e₁' = e₁ - n
  eThreeEq : e₃ = e₁' - n
  xFirstEq : indexType2 = xFirst2 a x
  xSecondEq : upperScale = xSecond3 C A₁ a x
  xThirdEq : xThird = xThird3 C A₁ a x
  xFinalEq : xFinal = xFinal2 C A₁ a x

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
