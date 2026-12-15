/- Reading edition
Formulates local relative height inequalities, summability and bounds for join defects,
logarithmic norm decompositions, and implications connecting these estimates to global
statements.
-/

import P.NumberFields.R.RelativeHeightAwayFromPrimeBoundsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

def LiftInfCompat : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.placeImage ℓ (U ⊓ U') = A.B.placeImage ℓ U ⊓ A.B.placeImage ℓ U'

def JoinDefectSummable : Prop :=
  ∀ (A : LocalExpansionData) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    (∀ ℓ : Nat.Primes, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.localJoinDefect ℓ U U'

def JoinDefectAwayBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.Generated U → A.Generated U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' ≤ A.B.joinDefectAwayFrom q U U'

def RelHeightUpper : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.frobeniusRelativeValue ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValuedLattice.rel U U'

def RelHeightSup : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.frobeniusRelativeValue ℓ a (U ⊔ U') V ≤ A.B.frobeniusRelativeValue ℓ a U V + A.B.frobeniusRelativeValue ℓ a U' V + A.B.localJoinDefect ℓ U U'

def RelHeightInf : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.frobeniusRelativeValue ℓ a V (U ⊓ U') ≤ A.B.frobeniusRelativeValue ℓ a V U + A.B.frobeniusRelativeValue ℓ a V U' + A.B.localJoinDefect ℓ U U'

def RelHeightLower : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValuedLattice.rel U U' ≤
      A.B.frobeniusRelativeValue ℓ a U U' + A.B.localJoinDefect ℓ U U'

def LogNormFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm2 a = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    logNormAwayFrom q a = ∑ ℓ ∈ (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def PoweredBoundAssembly : Prop := RelHeightUpper → LogNormFormula → RelativeHeightAwayBounds

def TriangleAssembly : Prop := RelHeightSup → RelHeightInf → RelHeightLower → LogNormFormula → JoinDefectAwayBound → RelativeHeightAwayJoinMeetBounds

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
