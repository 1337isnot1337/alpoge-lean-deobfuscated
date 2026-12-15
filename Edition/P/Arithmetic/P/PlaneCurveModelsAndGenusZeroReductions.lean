/- Reading edition
Formulates reductions from plane curve models and ramification estimates to explicit
integral point bounds and from simple pole generators to bounded genus-zero
parametrizations.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework
import P.Arithmetic.P.PlaneCurveGenusAndPoleHeightBounds
import P.Arithmetic.I.IntegralPointDichotomyAndParametrization
import P.Arithmetic.W.WittAuxiliaryPolynomialHeightReduction

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial IntermediateField Module PlaneModel2 D

def DegreeBound3 {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def IsPlaneFunctionFieldModel (G : MvPolynomial (Fin 2) AlgNumbers) {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def boundedShearedPlaneModel : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    IsPlaneFunctionFieldModel (MvPolynomial.map i G) x y →
    ∃ (M : ImportedModel K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : SaturatedFiltration Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.ForGenericSequence i C (algebraMap AlgNumbers Ω (i a₀) * y) ∧ DegreeBound3 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def ShiftedDerivativeNormDenominatorBound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (g n : ℕ) (s : Ω) (S : Finset AlgNumbers),
  Genus2 Ω g → {v : FunctionFieldPlace Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.IsGoodGenerator s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.coveringDegree ∧ ∃ l ≤ S.card * C.coveringDegree, ∀ A B : AlgNumbers[X], B ≠ 0 →
      (Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.coveringDegree < B.natDegree

def DehomogenizedEquationBounds : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω]
  (C : SaturatedFiltration Ω) (s : Ω) (a l : ℕ) (G : (BinaryPolynomial K)[X]), 1 ≤ a → 2 ≤ C.coveringDegree → WeightedMonicForm a C.coveringDegree G → AlgNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgNumbers[X], B ≠ 0 → (Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.coveringDegree < B.natDegree) →
    MonicRelationDegreeConditions a C.coveringDegree l (dehomogenizePermuted G) ∧ Irreducible ((dehomogenizePermuted G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      coefficientHeightSum2 (dehomogenizePermuted G) ≤ nestedCoeffHeightSum G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = evalBivariate8 (dehomogenizePermuted G) t₀ s₀

def sIntegralBoundFromModelEstimates : Prop :=
  RamifiedPlaceUniformizerRepresentation → BoundedAdaptedGeneratorExists → BoundedIntegralGeneratorEquation → boundedShearedPlaneModel → ShiftedDerivativeNormDenominatorBound → DehomogenizedEquationBounds → SIntegralPointHeightBound → sourceSiegel

def hyperbolicIntegralPointBound : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  sourceTypePrime (MvPolynomial.map (Int.castRingHom AlgNumbers) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def integralBoundFromSIntegralBound : Prop := sourceSiegel → hyperbolicIntegralPointBound

def verticalLineOrCurveWithPoles : Prop := ∀ G : MvPolynomial (Fin 2) AlgNumbers,
  (Irreducible G → (∃ a b : AlgNumbers, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, sourceTypePrime G g n) ∧
  ∀ g n, sourceTypePrime G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (t y : Ω) (A : AlgNumbers[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap AlgNumbers Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : ImportedModel ℚ δ Λ) : Prop := DegreeBound3 M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def HasUniqueSimplePole {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (o : FunctionFieldPlace Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : FunctionFieldPlace Ω, v ≠ o → v.1 u ≤ 1

def flatModelByInverseTranslation : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ImportedModel ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (y : Ω),
  M.ForGenericSequence (algebraMap ℚ AlgNumbers) C y → DegreeBound3 M.g M.g.natDegree →
    ∃ (M' : ImportedModel ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : SaturatedFiltration Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.ForGenericSequence (algebraMap ℚ AlgNumbers) C' (y * C'.t) ∧ Flat M'

def BoundedIntegralClosureGenerators2 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ImportedModel ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (y : Ω),
  M.ForGenericSequence (algebraMap ℚ AlgNumbers) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := value2 ((algebraMap AlgNumbers Ω).comp (algebraMap ℚ AlgNumbers)) C.t y
    (∀ ν, PlaneModel2.Sized2 (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin AlgNumbers {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin AlgNumbers {C.t}) w →
      ∃ (α : AlgNumbers[X][X]) (c : Fin r → AlgNumbers), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def spanningFromPoleClearingBounds : Prop := FinitePlaceBoundsAndIntegrality → LocalDerivativeLeadingTermEstimate → LocalFilterValuationBounds → RamifiedPlaceUniformizerRepresentation → BoundedFilterNumerator → BoundedIntegralClosureGenerators2

def flatModelPlacesAtInfinity : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ImportedModel ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (y : Ω),
  M.ForGenericSequence (algebraMap ℚ AlgNumbers) C y → Flat M → C.SimplePolesOfT ∧ (∀ v : FunctionFieldPlace Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : FunctionFieldPlace Ω → AlgNumbers, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : AlgNumbers[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (DegreeBound3 A e ↔ ∀ v : FunctionFieldPlace Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (DegreeBound3 A e → ∀ v : FunctionFieldPlace Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def GenusZeroSimplePoleParametrization : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (o : FunctionFieldPlace Ω),
  (Genus2 Ω 0 → ∃ u, HasUniqueSimplePole o u) ∧ ∀ u, HasUniqueSimplePole o u → AlgNumbers⟮u⟯ = ⊤ ∧
    ∃ Q : AlgNumbers[X], Q ≠ 0 ∧ Q.natDegree ≤ C.coveringDegree ∧ ∀ φ : Ω, (∀ v : FunctionFieldPlace Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : AlgNumbers[X], A.natDegree ≤ C.coveringDegree ∧ φ * aeval u Q = aeval u A

def boundedSimplePoleGenerator : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ImportedModel ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω)
  (y : Ω), M.ForGenericSequence (algebraMap ℚ AlgNumbers) C y → Flat M → Genus2 Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgNumbers) (A : (𝓞 E)[X][X]) (n : ℕ) (o : FunctionFieldPlace Ω),
      n ≤ (δ + 2) ^ 12 ∧ PlaneModel2.Sized2 A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      HasUniqueSimplePole o (value2 ((algebraMap AlgNumbers Ω).comp i) C.t y A /
        value2 ((algebraMap AlgNumbers Ω).comp (algebraMap ℚ AlgNumbers)) C.t y (.C M.Δ) ^ n)
def simplePoleFromSpanningAndPlaces : Prop := FinitePlaceBoundsAndIntegrality → BoundedIntegralClosureGenerators2 → flatModelPlacesAtInfinity → GenusZeroSimplePoleParametrization → BoundedIntegralKernelWitness → boundedSimplePoleGenerator

def BoundedRationalParametrization {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgNumbers) (A B Q : E[X]) (u : Ω), AlgNumbers⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, StatementData.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def flatGenusZeroParametrization : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ImportedModel ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω)
  (y : Ω), M.ForGenericSequence (algebraMap ℚ AlgNumbers) C y → Flat M → Genus2 Ω 0 → BoundedRationalParametrization C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def flatParametrizationFromSimplePole : Prop := boundedSimplePoleGenerator → flatModelPlacesAtInfinity → GenusZeroSimplePoleParametrization → BoundedIntegralKernelWitness → flatGenusZeroParametrization

def boundedGenusZeroParametrization : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω),
  Sized2 f δ H → IsPlaneFunctionFieldModel (MvPolynomial.map (Int.castRingHom AlgNumbers) f) x y → Genus2 Ω 0 →
    BoundedRationalParametrization x y δ ((δ + 2) ^ 200 * (H + 1))
def genusZeroParametrizationFromModels : Prop := boundedShearedPlaneModel → flatModelByInverseTranslation → flatGenusZeroParametrization → boundedGenusZeroParametrization

end ArithmeticCore.EffectiveDiophantineBounds
