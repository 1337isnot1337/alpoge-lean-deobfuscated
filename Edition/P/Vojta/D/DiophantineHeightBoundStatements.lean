/- Reading edition
Defines tangent log minors and several conjectural height bound statements over number
fields, including tangent place bounds, unit equation bounds, an abc type radical bound,
hypersurface bounds and period value bounds.
-/

import P.Vojta.E.EffectiveGrowthAndPolynomialBounds
import P.AdditionalResults.W.WeightedTangentMinorHeightBounds
import P.AdditionalResults.S.SingleModuleReexport

section

noncomputable section
namespace ArithmeticCore.V.Vojta
open StatementData NumberField Height MvPolynomial Module

def IsRegularSystemWithTangentFrame {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0

def tangentLogMinor {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det

def TangentMinorHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsRegularSystemWithTangentFrame ρ x v →
      HasSmallPolynomialRelation (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
        localHeightSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def UnitEquationHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), HasSmallPolynomialRelation (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logPrimeNorm2 w) +
      C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AbcRadicalBound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (abcRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def HypersurfaceHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PairBounded2 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded2 g (P.g j)

def PeriodRepresentationSized (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : importedCharts.ChartPresentation P m k f) : Prop :=
  m + k + N + 𝒞.numCharts + 𝒞.pairing_radical_bound + 𝒞.den ≤ g ∧ (∀ t, Bounded2 g (𝒞.s t) ∧ Bounded2 g (𝒞.r t)) ∧
    (∀ t i a, Bounded2 g (𝒞.c t i a)) ∧ ∀ t a l i, QuotOfSize2 g P.x (𝒞.u t a l i)

def PeriodValueHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : importedCharts.ChartPresentation P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), PairBounded2 g P T → PeriodRepresentationSized g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → HasSmallPolynomialRelation (e g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticCore.V.Vojta
