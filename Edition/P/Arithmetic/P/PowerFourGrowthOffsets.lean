/- Reading edition
Defines the base and auxiliary offsets, their combined and extended values, and a power of
four bound specialized to the base offset.
-/

import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity

namespace ArithmeticCore.E.GrowthParameters

def powerFourBound (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def baseOffset : ℕ := 6
def growthScale : ℕ := 22
def combinedOffset : ℕ := baseOffset + 1 + 2 * growthScale
def extendedOffset : ℕ := combinedOffset + 3
def basePowerFourBound (l : ℕ) : ℕ := powerFourBound baseOffset l

end ArithmeticCore.E.GrowthParameters
