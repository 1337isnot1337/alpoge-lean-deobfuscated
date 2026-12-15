/- Reading edition
Defines logarithmic Jacobians and specialization data, then formulates bounds relating
specialized determinants, polynomial relations, heights and number field discriminants.
-/

import P.ExplicitBounds.U.UniformModelImpliesPairHeight
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart2
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

noncomputable section

namespace ArithBounds

open NumberField Height Module StatementData

def logWronskian {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun a i => d a (u i) / u i).det

structure _root_.ArithmeticCore.V.RationalPoint2 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def _root_.ArithmeticCore.V.RationalPoint2.val {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def _root_.ArithmeticCore.V.localHeightSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure TranscendenceDerivationData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  hFG7 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] TranscendenceDerivationData.field TranscendenceDerivationData.charZero

def DualDerivationsExist3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    IsTranscendenceBasis κ T → ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧
      ∀ i j, D i (T j) = if i = j then 1 else 0

def SpecializedLogJacobianComparison : Prop :=
  ∀ (X : TranscendenceDerivationData) (K₀ : Type) [Field K₀] [CharZero K₀],
    (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
    (derivBasis : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
    ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
    (∀ a, logWronskian derivBasis (u a) ≠ 0) →
      ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
        ∀ (F : Type) [Field F] (z : ArithmeticCore.V.RationalPoint2 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
          ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) →
            ∀ a, ∃ e : Fin X.s → Fin n, z.val (logWronskian X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
              w (z.val ψ * z.val (ι (logWronskian derivBasis (u a)))) ≤
                N * μ * w (z.val (logWronskian X.D (ι ∘ u a ∘ e))) ∧
              (IsNonarchimedean w → w (z.val ψ * z.val (ι (logWronskian derivBasis (u a)))) ≤
                μ * w (z.val (logWronskian X.D (ι ∘ u a ∘ e))))

def SmallHeightPolynomialRelation2 (𝒟 : Set ℕ) : Prop :=
  ∀ (X : TranscendenceDerivationData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β i, ξ β i ≠ 0) → (∀ β, logWronskian X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧
      ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (z : ArithmeticCore.V.RationalPoint2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) →
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
            (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
            δ * d * J ≤ ArithmeticCore.V.localHeightSum (fun β => z.val (logWronskian X.D (ξ β)))
              (fun β i => z.val (ξ β i)) a b →
            ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧ MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def LogJacobianHeightBound4 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
    (∀ β i, u β i ≠ 0) → (∀ β, P.logWronskian (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : ArithmeticCore.V.RationalPoint2 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        ArithmeticCore.V.localHeightSum (fun β => z.val (P.logWronskian (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def NonDensityOfUnboundedConductor : Prop := UnboundedSpecializationConductor → HypersurfaceNonDensity

end ArithBounds
