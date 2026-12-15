/- Reading edition
States height bound propositions asserting that, for places into number fields satisfying
integrality conditions, logarithmic heights of subfield elements are bounded by
discriminant and parameter heights.
-/

import P.Arithmetic.W.WeightedSystemImportBridge
import P.Arithmetic.S.SpecializationComposition

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height IntermediateField
open ArithmeticCore.ImportedLogarithmicSpecialAck (IsPlaceOn IsFieldPlace)

namespace ArithmeticCore.PluriformRegularity

def SpecializationHeightBound3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m r β : ℕ) (τ : Fin p → K)
  (f : Fin (p + 1) → K) (t : Fin r → k) (D : Fin p → Derivation k K K) (u : Fin β → Fin p → K) (S : Finset k)
  (T₀ : Finset K), (⊤ : IntermediateField ℚ k).FG → IsTranscendenceBasis ℚ t → AlgebraicIndependent k τ → f 0 ≠ 0 →
  AlgebraicIndependent k (fun l : Fin p => f l.succ / f 0) → (∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i)) →
  (∀ a i, D a (τ i) = if a = i then 1 else 0) →
  (∀ b, ImportedLogarithmicSpecialAck.logJacobian4 D (u b) ≠ 0 ∧ ∀ i, u b i ∈ adjoin k (Set.range τ ∪ Set.range f)) →
  (∀ a ∈ T₀, IsAlgebraic (adjoin k (Set.range τ)) a) → ∃ G₀ : Finset K, T₀ ⊆ G₀ ∧
    (∀ a ∈ G₀, a ∈ T₀ ∨ a ∈ adjoin k (Set.range τ ∪ Set.range f)) ∧ ∀ (C₁ : ℝ) (d : ℕ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F) (B : ℝ), finrank ℚ F = d → 0 ≤ B → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ q : ℚ, (q : K) ∈ z.A) → (∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * placeLogSum (fun c => z.val (ImportedLogarithmicSpecialAck.logJacobian4 D (u c))) (fun c i => z.val (u c i)) a b +
          C₁ * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + B)) → ∀ a ∈ G₀, logHeight₁ (z.val a) ≤
            C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + B)

def SubfieldHeightBound2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
  (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E) (f : Fin (p + 1) → E) (T₀ : Finset E), HasTrdeg2 L E p →
  Δ.HasIndependentRegularPowers m (fun a => (τ a : K)) (fun i => (f i : K)) → ∃ (r : ℕ) (t : Fin r → L) (G : Finset K) (G₀ : Finset E),
    AlgebraicIndependent ℚ t ∧ T₀ ⊆ G₀ ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F)
      (T : Finset F), finrank ℚ F = d → IsPlaceOn z G → (∀ a ∈ G₀, (a : K) ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.toImported.IsGeometricallyGood z w) → ∀ a ∈ G₀, logHeight₁ (z.val (a : K)) ≤
        C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap L K (t i))) + ∑ c ∈ T, logHeight₁ c)

def FinitePlaceConditionOfComposition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X) (F N : Type)
  [Field F] [Algebra F L] [Field N] [NumberField N] (s : RationalPoint2 K F) (π : RationalPoint2 F N) (y : Fin (X.M + 1) → F)
  (T : Finset F) (w : FinitePlace N), IsPlaceOverPoint X s.A s.φ y → IsTIntegralWeightedPoint Δ T y → IsFieldPlace π →
  (∀ j l, aeval X.x (Δ.eqn j l) ∈ coordinateSubfield X F) → (∀ c ∈ T, c ∈ π.A ∧ w (π.val c) ≤ 1) →
    Δ.toImported.IsGeometricallyGood (ImportedLogarithmicSpecialAck.IntegralRatioFiniteness.comp π s) w

end ArithmeticCore.PluriformRegularity
