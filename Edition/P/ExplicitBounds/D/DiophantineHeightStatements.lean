/- Reading edition
Defines five quantitative propositions and proves none of them. The functions e and C are
arbitrary parameters. The propositions state a tangent determinant height bound, a unit sum
height bound, a radical bound for coprime integer tuples summing to zero, a hypersurface
height bound, and a period representation height bound. Each allows an exceptional
alternative: a small polynomial relation, or a bounded homogeneous polynomial vanishing at
the point. The height bounds carry a discriminant term C g (finrank ℚ F) *
(1 + Real.log |(discr F : ℝ)|), except the radical bound, which has the form
K g * (abcRadical (∏ j, a j).natAbs) ^ (1 + 1 / (g + 1)).
-/

import P.Vojta.D.DiophantineHeightBoundStatements
import P.AdditionalResults.W.WeightedTangentMinorHeightBounds
import P.ExplicitBounds.C.ChartRepresentationsAndLocalHeightBounds
import P.Vojta.E.EffectiveGrowthAndPolynomialBounds

noncomputable section

namespace ArithBounds.EffectiveChain

open ArithmeticCore.V.Vojta StatementData _root_.NumberField Height MvPolynomial Module

def tangentDeterminantBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v → HasSmallPolynomialRelation (e g) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
          (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor x v (a w) ≠ 0) → (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor x v (b w) ≠ 0) →
          ArithmeticCore.V.localHeightSum (ArithmeticCore.V.Vojta.tangentLogMinor x v) (fun I s => x (I s)) a b ≤
            (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
              C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def unitSumHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    HasSmallPolynomialRelation (e g) x ∨
      logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
        (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          ArithmeticCore.V.importedCharts.logPrimeNorm2 w) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def radicalExceptionBound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧
        eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (abcRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def hypersurfaceHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N →
    Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
      aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧
          aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def periodRepresentationBound2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : ArithmeticCore.V.importedCharts.ChartPresentation P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ArithmeticCore.V.Vojta.PairBounded2 g P T → ArithmeticCore.V.Vojta.PeriodRepresentationSized g 𝒞 → (∀ i, Bounded2 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      HasSmallPolynomialRelation (e g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end ArithBounds.EffectiveChain
