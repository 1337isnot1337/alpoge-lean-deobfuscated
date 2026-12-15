/- Reading edition
Defines implications connecting core field counts, restricted ramification, discriminant
multiplicity, nearly linear counts, index-sensitive counts, power classes and class group
torsion.
-/

import P.Arithmetic.D.DiscriminantAndTorsionCountingBounds

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions
open ArithmeticCore ArithmeticCore.Variants2 ArithmeticCore.Variants2.ExplicitConstants2 ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFields2

def UnramifiedOutsideFromCore : Prop :=
  ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.discrDvdPow → BoundedDiscriminantSupportCount C → UnramifiedOutsideWith2
      (supportCountConstant C)

def MultiplicityFromUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideWith2 C → DiscriminantMultiplicityWith2 C

def NearlyLinearFromMultiplicity : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityWith2 C → NearlyLinearWith2 C

def MalleUpperFromUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.RamifiedPrimeHasIndexPowerDivisor → UnramifiedOutsideWith2 C → MalleUpperWith2
      C

def PowerClassesFromUnramifiedOutside : Prop := ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.kummerDiscrPrimes →
    FieldCounting.DiscriminantTools.RadicalClassesPerExtensionBound →
  UnramifiedOutsideWith2 C → LocalPowerClassCount (powerClassCountConstant C)

def ClassGroupTorsionFromPowerClasses : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, LocalPowerClassCount C → ClassGroupTorsionWith2 C

end ArithBounds.CountingFieldsBounds2.FieldCountReductions
