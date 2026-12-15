import Mathlib.LinearAlgebra.Matrix.Notation
import RationalAbc.Auxiliary.Calculus

/-!
# Vanishing on three substitutions

Write (A, U, V) for the three Witt vectors of variables and a = Uᵉ V.
The three tests evaluate the same polynomial at (a, A), (A, a) and
(a − A, A). Each test measures divisibility by the head variable of U.

We need a bound for every derivative. For an exponent vector I the
allowed loss is (e + m + 1) times its normalized weight. An intersection
of inverse images packages the simultaneous bounds as a submodule.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

section Spaces
variable (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]

-- Project 11 · P.M36453 · lines 43–43
def weightAtMost (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | indexWeight p ω a ≤ γ}

end Spaces

section Membership
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 90–90
theorem mem_weightAtMost_iff : Q ∈ weightAtMost p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a ≤ γ := Iff.rfl

end Membership

-- Project 11 · P.M41727 · lines 106–106
abbrev SevenTuple (A : Type) := Fin 7 → A

-- Project 11 · P.M57832 · lines 20–21
-- The larger construction tracks seven entries. Only the first two enter these tests.
def substitutionTuple {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : SevenTuple A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]

section Vanishing

-- Project 11 · P.M01690 · lines 13–24
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def vanishingPoint (v : Fin 3) (e : ℕ) :
    WittFamily p (Fin 2) (WittCoordinatePolynomial K (constantDepth 3 (m + 1))) :=
  ![substitutionTuple v e (wittVariables p (constantDepth 3 (m + 1)) K) 0,
    substitutionTuple v e (wittVariables p (constantDepth 3 (m + 1)) K) 1]

-- This is the coordinate (1, 0), the zeroth coefficient of U.
def vanishingCoord : WittCoordIdx (constantDepth 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def supportLowerBound (s : ℝ) : Submodule K (WittCoordinatePolynomial K (constantDepth 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (vanishingCoord m) : ℝ) / (p : ℝ) ^ m}

-- Take the preimage of the required support bound under each derivative and evaluation.
def vanishingConditions (v : Fin 3) (e : ℕ) (g : ℝ) :
    Submodule K (WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :=
  ⨅ I : WittMultiIndex (constantDepth 2 (m + 1)),
    (supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I)).comap
      ((evalWitt K _ (vanishingPoint p K m v e)).toLinearMap ∘ₗ wittDerivative p K I)

-- Project 11 · P.M01690 · lines 33–37
variable {p K m} {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}

theorem mem_vanishingConditions_iff {v : Fin 3} {e : ℕ} {g : ℝ} :
    P ∈ vanishingConditions p K m v e g ↔
      ∀ I, evalWitt K _ (vanishingPoint p K m v e) (wittDerivative p K I P) ∈
        supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) := by
  simp [vanishingConditions, Submodule.mem_iInf]

end Vanishing

section Pair

-- Project 11 · P.M53904 · lines 20–20
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

-- Project 11 · P.M53904 · lines 26–27
def powerPair (e : ℕ) : WittFamily p (Fin 2) (WittCoordinatePolynomial K (constantDepth 3 (m + 1))) :=
  ![wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2,
    wittVariables p (constantDepth 3 (m + 1)) K 0]

end Pair

-- Project 11 · P.M53904 · lines 48–59
-- Stage one. A gap g in the support gives a factor U₀^g.
def SupportDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ)
      (e g : ℕ) (Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    ¬ p ∣ e → SupportCondition p K m e g Q →
      X (vanishingCoord m) ^ g ∣ evalWitt K _ (powerPair p K m e) Q

-- Stage two. Multiply by the indicated power of U₀ to compensate for differentiation.
def DerivativeDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ)
      (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e g : ℕ)
      (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
      (I : WittMultiIndex (constantDepth 2 (m + 1))),
    B' * B = 1 →
    X (vanishingCoord m) ^ g ∣ evalWitt K _ (applyFrame B' (powerPair p K m e)) P →
    X (vanishingCoord m) ^ g ∣
      X (vanishingCoord m) ^ ((e + m) * (slotDegree p I 0 + slotDegree p I 1)) *
        evalWitt K _ (applyFrame B' (powerPair p K m e)) (wittDerivative p K I P)

-- Stage three. One nonzero polynomial must pass both degree bounds and all three tests.
def AuxiliaryPolynomialExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ)
      (D i N : ℕ) (T : ℝ),
    0 < T → 1 ≤ m → 1 ≤ i → HarmonicBalance 3 m D i N T →
    ∃ P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)),
      P ≠ 0 ∧ P ∈ exactWeight p _ K 1 N ∧
      (∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight {j}) (N - D - i)) ∧
      ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ vanishingConditions p K m v e ((e - 1) * D)

-- Project 11 · P.M53904 · lines 62–62
def VanishingFromSupport : Prop :=
  PolynomialWithSupport → SupportDivisibility → DerivativeDivisibility → AuxiliaryPolynomialExists

end RationalAbcReading.Auxiliary
