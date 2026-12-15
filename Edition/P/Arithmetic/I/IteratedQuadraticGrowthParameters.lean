/- Reading edition
Defines a power-of-four bound, iterates the map N ↦ (N + 1)N, and fixes numerical
parameters for the resulting growth estimates.
-/

import P.Arithmetic.U.UniformArithmeticVanishingBounds

namespace ArithmeticCore.E.GrowthParameters

def powerFourBound (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1

def quadraticStep (N : ℕ) : ℕ := (N + 1) * N

def iteratedQuadraticStep (S N : ℕ) : ℕ := quadraticStep^[S] N

def baseOffset : ℕ := 6

def auxiliaryOffset : ℕ := 22

def combinedOffset : ℕ := baseOffset + 1 + 2 * auxiliaryOffset

def extendedOffset : ℕ := combinedOffset + 3

def basePowerFourBound (l : ℕ) : ℕ := powerFourBound baseOffset l

end ArithmeticCore.E.GrowthParameters
