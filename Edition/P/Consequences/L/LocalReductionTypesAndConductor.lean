/- Reading edition
Defines reduction types through p-adic divisibility tests, local conductor exponents from
integral models, the global conductor and rational curve classes of bounded conductor.
-/

module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

inductive KodairaSymbol2 where
  | importedTypeI (n : ℕ)
  | importedTypeII
  | importedTypeIII
  | importedTypeIV
  | importedTypeIStar (n : ℕ)
  | importedTypeIVStar
  | importedTypeIIIStar
  | importedTypeIIStar

def KodairaSymbol2.componentCount2 : KodairaSymbol2 → ℕ
  | importedTypeI n => max n 1
  | importedTypeII => 1
  | importedTypeIII => 2
  | importedTypeIV => 3
  | importedTypeIStar n => n + 5
  | importedTypeIVStar => 7
  | importedTypeIIIStar => 8
  | importedTypeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders2 (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin2 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc2 (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders2 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders2 W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition2 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsTateForm2 (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol2 → Prop
  | .importedTypeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .importedTypeII => HasCuspAtOrigin2 W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .importedTypeIII => HasCuspAtOrigin2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .importedTypeIV => HasCuspAtOrigin2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .importedTypeIStar 0 => HasCoefficientOrders2 W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W
  | .importedTypeIStar (n + 1) => HasStarOrders2 W (n + 1) ∧ SatisfiesStarCondition2 W (n + 1)
  | .importedTypeIVStar => HasCoefficientOrders2 W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .importedTypeIIIStar => HasCoefficientOrders2 W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .importedTypeIIStar => HasCoefficientOrders2 W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf2 (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def importedOggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsModelOf2 W E ∧ IsTateForm2 W κ ∧
    f + κ.componentCount2 = W.Δ.valuation + 1}

noncomputable def importedConductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (importedOggValues E)

noncomputable def importedConductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ importedConductorExponent (E.baseChange ℚ_[p])

def RationalCurveClass : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def rationalCurveClass (E : WeierstrassCurve ℚ) : RationalCurveClass := Quotient.mk _ E

def classesOfConductorAtMost (X : ℝ) : Set RationalCurveClass :=
  {κ | ∃ E : WeierstrassCurve ℚ, rationalCurveClass E = κ ∧ E.Δ ≠ 0 ∧ (importedConductor E : ℝ) ≤ X}

def shortWeierstrassCurve (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def shortLocalConductorExponent (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    importedConductorExponent ((shortWeierstrassCurve A B).baseChange ℚ_[p])
  else 0

end ArithmeticResults.ConductorCount2
