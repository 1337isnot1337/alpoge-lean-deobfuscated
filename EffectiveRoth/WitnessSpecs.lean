import EffectiveRoth.WittSetup
import EffectiveRoth.WitnessParameters
import RationalAbc.WeightedPoint.Vanishing

/-!
# Witness specifications for Effective Roth's Theorem

Reading edition of project 11 (`P.M75506` and `P.M10391`, plus the shared
auxiliary definitions from `P.M05058` and `P.M74725`), Alpöge–Anonymous–Claude.

Reuses the Witt-coordinate polynomial, weight filtration, derivative ideal,
and null-filtration infrastructure from `RationalAbc.*` together with the
binary-form definitions from `EffectiveRoth.Basic`, and defines the Roth
witness predicates and stage parameters so that every specification matches
project 11 definitionally (`rfl`).
-/

namespace EffectiveRothReading

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

-- Project 11 · P.M05058 · lines 18–23
/-- Value-relation polynomial `X₂ - Φ(X₀, X₁)` in three variables. -/
def valueRelationPoly (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

/-- Integer triple `(x, y, Φ(x, y))` associated with a binary form `Φ`. -/
def formValuePoint (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ :=
  ![x, y, evalForm Φ x y]

-- Project 11 · P.M74725 · line 8
/-- Elimination degree bound `(N + S + 4) ^ (2 * S + 2)`. -/
abbrev elimDegreeBound (S N : ℕ) : ℕ := elimBound S N

-- Project 11 · P.M10391 · lines 35–51
/-- Active factors at stage 0 (`X₁, 1`) and positive stages (`X₀, X₁`). -/
def witnessStageFactor : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

/-- Exponents applied to the stage factors: `(K, 0)` at stage 0, `(g, g)` later. -/
def witnessStageExponent (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

/-- Weight budgets at stage 0 (`γ₀`) and positive stages (`γ₁`). -/
def witnessStageWeight (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

/-- Existence of a stage-2 null-filtration polynomial nonvanishing at `(x, y, F(x, y))`. -/
def NonvanishingWitnessAt (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (x y : ℤ) (τ : Fin 3 → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ nullFiltration p (PrimeFieldClosure p) n k
      (fun j => aeval (wittVariables p (constantDepth 3 n) (PrimeFieldClosure p))
        (valueRelationPoly F j))
      τ (witnessStageWeight γ₀ γ₁)
      (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
        witnessStageExponent K (3 * h) j f) 2,
    evalWitt (PrimeFieldClosure p) (constantDepth 3 n)
      (integerWittPoint p (PrimeFieldClosure p) (formValuePoint F x y)) P ≠ 0

/-- Full nonvanishing witness property at parameters `(n, d, k, K, h, e, t₀, κ)`. -/
def NonvanishingWitness (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (formNorm F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalForm F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam →
    0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam →
    0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    NonvanishingWitnessAt p n k K h F x y τ
      (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

-- Project 11 · P.M75506 · lines 32–136
/-- Good reduction modulus bound for squarefree binary forms. -/
def GoodReductionProp : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (formNorm F)) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
        ¬ (p : ℤ) ∣ evalForm F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeFieldClosure p)) F)

/-- Witt factorization of a squarefree form at a prime of good reduction. -/
def WittFactorizationProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalForm F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeFieldClosure p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeFieldClosure p),
      (∀ j < n, (wittEvalForm p n F).coeff j = (∏ i, linearWittForm p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧
      ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

/-- Existence of a nonzero auxiliary Witt polynomial of weight `e` in all factor ideals. -/
def AuxiliaryWittPolynomialAt (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeFieldClosure p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n),
      Q ≠ 0 ∧ Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 e ∧
      ∀ i, Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n (α i) (β i)) ν

/-- Transfer from individual linear factor ideals to the product ideal with `X₁^K` factor. -/
def SeparatedFactorsProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeFieldClosure p))
    (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) (E : ℝ),
    1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 E →
    (∀ i, Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
      (linearWittForm p n (α i) (β i)) t) →
    liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (∏ i, linearWittForm p n (α i) (β i)) t

/-- Witt differentiation lowers the approximation-ideal threshold by at most the weight of `I`. -/
def DerivativeShiftProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeFieldClosure p))
    (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
    (ν c : ℝ) (I : WittMultiIndex (constantDepth 2 n)),
    Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (linearWittForm p n α β) ν →
    indexWeight p 1 I ≤ c →
    wittDerivative p (PrimeFieldClosure p) I Q ∈
      approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (linearWittForm p n α β) (ν - c)

/-- Elimination of higher-level Witt variables into a homogeneous binary form. -/
def EliminationBoundProp : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → elimBound (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : WittCoordinatePolynomial K (constantDepth 2 n)) (γ : ℝ),
      Q ≠ 0 → Q ∈ exactWeight p (constantDepth 2 n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ elimBound (2 * (n - 1)) N₁ ∧
        liftForm p (constantDepth 2 n) K h ∈ derivativeIdeal p (4 * n - 1) Q

/-- Decomposition of `(X₀ X₁)^(2H)` modulo `X₁^(H - δ) h` and `X₁^(3H)` / `X₀^(3H)`. -/
def BinaryFormDecompProp : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ),
    h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

/-- Coordinate transfer from the two-variable approximation ideal to the three-variable weighted bound. -/
def CoordinateTransferProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (A : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ),
    1 ≤ n → F.IsHomogeneous d →
    A ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 E →
    E ≤ k →
    A ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (wittEvalForm p n F) t →
    0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam →
    0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam →
    0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 k ⊓
        weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) τ
          (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      embedTwoToThree p n A - P ∈
        relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) *
          weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 E

/-- Nonvanishing of `(X₀ X₁)^(2H)` lifted to Witt coordinates when `p ∤ x y`. -/
def ProductNonvanishingProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ),
    1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    evalWitt (PrimeFieldClosure p) (constantDepth 3 n)
      (integerWittPoint p (PrimeFieldClosure p) (formValuePoint F x y))
      (liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0

/-- Main witness assembly implication combining all eight arithmetic and Witt-algebraic inputs. -/
def NonvanishingWitnessOfInputs : Prop :=
  GoodReductionProp → WittFactorizationProp → SeparatedFactorsProp → DerivativeShiftProp →
    EliminationBoundProp → BinaryFormDecompProp → CoordinateTransferProp → ProductNonvanishingProp →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → WitnessConstraints n d k K h e t₀ ν →
      AuxiliaryWittPolynomialAt n d e ν → NonvanishingWitness n d k K h e t₀ κ

end

end EffectiveRothReading
