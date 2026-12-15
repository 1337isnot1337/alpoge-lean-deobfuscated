/- Reading edition
Defines a field of moduli workflow for curve function fields of large genus, stating that
Wronskian determinants over generic places yield height bounds for frames and that
compatible transcendence data exists.
-/

import P.Arithmetic.H.HeightsAndSpecializationQuantifier
import P.Arithmetic.I.ImportedHypothesisBundles
import P.Arithmetic.F.FieldOfModuliDefinition

noncomputable section

namespace ArithmeticCore.CurveModuli

open ValuedFunctionFields curve2 IntermediateField
open scoped NNReal

def LargeGenusHeightDifferenceBound : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ genus2 Ω F → IsPairingNondegenerate X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ (b : NormalizedPlace L t) (p : ℝ), admitsChainWeightBound L X b.1 p →
      logSizeDifferenceWithCorrection b.1 P N c ≤ w * (size2 (determinantNorm Ω (gaussSupNorm X 2 b.1) e) - p)) ∧
    forAllCompatibleSpecializations X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : WeightedCopyFamily L F' t, C.X = X' → ε * C.twelveLambdaSubMeanDelta ≤ ht L t i P - ht L t i N

def FlatnessWitnessHeightBound : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F), 2 ≤ genus2 Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    forAllCompatibleSpecializations X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : WeightedCopyFamily L F' t, C.X = X' → ht L t i χ ≤ c * C.twelveLambdaSubMeanDelta

def CurveDescentToAlgebraicClosure : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F],
  2 ≤ genus2 Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (fieldOfModuli2 k Ω F) Ω) F₀)
    (_ : IsCurveFunctionField (algebraicClosure (fieldOfModuli2 k Ω F) Ω) F₀) (j : F₀ →+* F),
      IsFunctionFieldBaseChange (algebraMap (algebraicClosure (fieldOfModuli2 k Ω F) Ω) Ω) j

structure TranscendenceBasisDescentData (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * genus2 Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, LiftsToFunctionField F σ
  tricanonicalSectionGenerators : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def forAllCompatibleLargeGenus (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [IsCurveFunctionField Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), TranscendenceBasisDescentData k Ω F x δ → 10 ^ 20 ≤ genus2 Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure GenericPlace (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def jacobianDet5 (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def WronskianPlaceBound : Prop := forAllCompatibleLargeGenus fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), IsPairingNondegenerate X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), GenericPlace k O z →
      ∃ (t : K) (L : Subfield Ω) (b : NormalizedPlace L (algebraMap K Ω t)), t ∈ O ∧ FunctionFieldBase L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ jacobianDet5 δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : NormalizedPlace L (algebraMap K Ω t), b.IsPullbackBy σ b' ∧ admitsChainWeightBound L X b'.1
          (size2 (determinantNorm Ω (gaussSupNorm X 2 b'.1) e) - size2 (b'.1 (J / algebraMap K Ω (jacobianDet5 δ t z))))

def HasBoundedFibers : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  3 ≤ genus2 Ω F → IsPairingNondegenerate X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), FunctionFieldBase L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : IsCurveFunctionField Ω' F') (C : WeightedCopyFamily L F' t)
      (j : F →+* F'), IsFunctionFieldBaseChange i j ∧ C.X.x = j X.x

def UniformJacobianDenominatorClearing : Prop := forAllCompatibleLargeGenus fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), GenericPlace k O z →
    ∃ t ∈ O, jacobianDet5 δ t z ≠ 0 ∧ f / jacobianDet5 δ t z ^ n ∈ O ∧ ∀ i, x i * (f / jacobianDet5 δ t z ^ n) ∈ O

def CompatibleDataExists : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (r : ℕ),
  r + 4 = 3 * genus2 Ω F → Algebra.trdeg k (fieldOfModuli2 k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (fieldOfModuli2 k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : IsCurveFunctionField Ω₀ F₀) (x : Fin (r + 1) → fieldOfModuli2 k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        TranscendenceBasisDescentData k Ω₀ F₀ x δ

end ArithmeticCore.CurveModuli
