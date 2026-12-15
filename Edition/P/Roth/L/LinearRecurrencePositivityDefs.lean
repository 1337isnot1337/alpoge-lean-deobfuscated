/- Reading edition
Defines dominant exponential-polynomial parts, multiplicity classes, effective sign and
window bounds, and decidability statements for positivity and ultimate positivity of
integer linear recurrences.
-/

import P.Roth.R.RecurrenceZeroPeriodicityConstants
import P.Roth.I.IntegerRecurrencePositivityDecision

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

def IsRecurrence2 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence2 a u ∧ (recurrenceCharPoly2 a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassForm2 (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum2 β Q m

def IsRecList2 (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly2 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus2 {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices2 {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus2 β

def dominantPart2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices2 β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices2 β).sup fun i => (Q i).natDegree

def dominantLead2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices2 β, (Q i).coeff (dominantDegree2 β Q) * β i ^ m).re

def dominantCount2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices2 β, ((Q i).natDegree + 1)

def IsStableClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart2 β Q x m

def IsOscillatingClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead2 β Q m < 0

def IsCriticalClass2 (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart2 β Q x m =
      dominantModulus2 β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass2 β Q ∨ IsOscillatingClass2 β Q ∨ dominantCount2 β Q ≤ 5 ∨ dominantCount2 β Q = 7 ∨
    (dominantCount2 β Q = 6 ∧ ¬IsCriticalClass2 7 β Q)

def ClassesSatisfy2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod2 k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm2 u (skolemPeriod2 k) r β Q → 0 < s → P s β Q

def ClassFormExists2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q

def ClassFormCount2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def SignThresholdWith2 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod2 k * m + r) : ℝ) * dominantPart2 β Q m m

def SignThresholdEffective2 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith2 N

def NonnegCaseThreshold (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      IsStableClass2 β Q → ∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod2 k * m + r)

def NegativeLeadingWindow (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      IsOscillatingClass2 β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (skolemPeriod2 k * m + r) < 0

def LowMultiplicityDichotomy : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      0 < s → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        6 ≤ dominantCount2 β Q ∧ dominantCount2 β Q ≠ 7

def MultSixNegativeWitness (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      dominantCount2 β Q = 6 → ¬IsCriticalClass2 7 β Q → ¬IsStableClass2 β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod2 k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod2 k * m + r) < 0

def ClassDichotomyWith2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence2 k H a u → ∀ r < skolemPeriod2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm2 u (skolemPeriod2 k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod2 k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod2 k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod2 k * m + r) < 0)

def ClassDichotomyEffective2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith2 P N N'

def PositivityDecisionOn2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList2 a init →
    ClassesSatisfy2 P a.length (listRecurrence2 a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence2 a init m)

def UltimatePositivityDecisionOn2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList2 a init →
    ClassesSatisfy2 P a.length (listRecurrence2 a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence2 a init m)

def PositivityStableOrOscillating2 : Prop :=
  ClassDichotomyEffective2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
    PositivityDecisionOn2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
      UltimatePositivityDecisionOn2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q)

def PositivitySimpleDominant2 : Prop :=
  PositivityDecisionOn2 (fun _ β Q => dominantDegree2 β Q = 0) ∧
    UltimatePositivityDecisionOn2 (fun _ β Q => dominantDegree2 β Q = 0)

def PositivityTame2 : Prop :=
  ClassDichotomyEffective2 (fun _ β Q => IsTameClass2 β Q) ∧
    PositivityDecisionOn2 (fun _ β Q => IsTameClass2 β Q) ∧
      UltimatePositivityDecisionOn2 (fun _ β Q => IsTameClass2 β Q)

def PositivityOrderFive2 : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList2 a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence2 a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence2 a init m)

end ArithmeticCore.Roth2.Positivity2
