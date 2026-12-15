/- Reading edition
Defines the sl2-type bracket, its adjoint matrix, the Ω-form of derivations on frame data,
frame matrices, Legendre parameters, and the propositional ingredients assembling into the
differential modular rank dichotomy.
-/

import Mathlib
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.S

noncomputable section

def monoElt {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def bracketField {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => monoElt (u i) (v i)

def adMatrix {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => monoElt p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - CyclicIsogenyBounds.a l * s * δ l) - (δ s + 2 * CyclicIsogenyBounds.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + CyclicIsogenyBounds.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * CyclicIsogenyBounds.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + CyclicIsogenyBounds.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + CyclicIsogenyBounds.a l * r ^ 2) * δ l) / s]

def omegaFamily {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def omegaSpan (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (omegaFamily (C := C) t l s r))

def copyIndex (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def constantSolutions (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((omegaSpan C t l s r).restrictScalars C).comap (copyIndex C K ι)

def frameMatrix2 {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def frameApply {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (frameMatrix2 t s r).mulVec q

def rootScale2 {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def legendreLambda {F : Type} [Field F] (e0 e1 e2 : F) : F := rootScale2 e0 e1 * (e2 - e0)

def shiftedQuasiPeriod {F : Type} [Field F] (P e0 e1 e2 : F) : F := rootScale2 e0 e1 * P - (2 * legendreLambda e0 e1 e2 - 1) / 3

def jInvariantLegendre {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def restrictDerivation7 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)) : Prop where
  s_ne_zero2 : ∀ i, s i ≠ 0
  lNeZero : ∀ i, l i ≠ 0
  lNeOne : ∀ i, l i ≠ 1
  tTranscendental : ∀ i, Transcendental C (t i)
  lTranscendental : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  frameEquations : ∀ D ∈ IsDirectSumDecomposition, ∀ i, D (t i) = CyclicIsogenyBounds.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * CyclicIsogenyBounds.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + CyclicIsogenyBounds.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ IsDirectSumDecomposition, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ IsDirectSumDecomposition, D f = 0) → ∃ c : C, algebraMap C K c = f

def TrdegUnionSubadditive : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), growthRate C (A ∪ B) ≤ growthRate C A + growthRate C B

def AlgebraicUnionPreservesDegree : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → growthRate C (A ∪ B) = growthRate C B

def TrdegTowerFormula : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    growthRate C (A ∪ B) = growthRate C B + growthRate (IntermediateField.adjoin C B) A

def TrdegBaseExtensionLe : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), growthRate C' A ≤ growthRate C A

def TrdegInvariantUnderRelations : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, growthRate C (x '' S) = growthRate C (y '' S)

def KrullDimEqTrdeg : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((quotientTranscendenceDegree q : ℕ) : ℕ∞) = growthRate ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def DerivationExistsTranscendental : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def DerivationKillsAlgebraic : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def DerivationRankLeTrdeg : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ growthRate K (Set.univ : Set F)

def DerivationRestrictsToAdjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def DerivationPreservesAlgebraicAdjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def ConstantsPreservedFiniteExtension : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def RamanujanRootDerivative : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def LegendreFormFromRamanujan : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        rootScale2 e0 e1 ≠ 0 ∧ legendreLambda e0 e1 e2 ≠ 0 ∧ legendreLambda e0 e1 e2 ≠ 1 ∧
        D t = CyclicIsogenyBounds.a (legendreLambda e0 e1 e2) * rootScale2 e0 e1 * D (legendreLambda e0 e1 e2) ∧
        D (rootScale2 e0 e1) =
          -2 * CyclicIsogenyBounds.a (legendreLambda e0 e1 e2) * shiftedQuasiPeriod P e0 e1 e2 * rootScale2 e0 e1 * D (legendreLambda e0 e1 e2) ∧
        D (shiftedQuasiPeriod P e0 e1 e2) =
          -(1 / 2 + CyclicIsogenyBounds.a (legendreLambda e0 e1 e2) * shiftedQuasiPeriod P e0 e1 e2 ^ 2) * D (legendreLambda e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = jInvariantLegendre (legendreLambda e0 e1 e2)

def FrameTrdegBound : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = jInvariantLegendre (l i)) →
      growthRate C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        growthRate C (Set.range t) + growthRate C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def DerivationProjectionNonzero : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, restrictDerivation7 D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, restrictDerivation7 D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def RamanujanToLegendreTransfer : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (IsDirectSumDecomposition : Set (Derivation C K K)),
        Std C K ι t' l s r IsDirectSumDecomposition ∧
        growthRate C (Set.univ : Set K) ≤
          growthRate C (Set.range t) + growthRate C (Set.range (jInvariantFromQR Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, growthRate C ({t' i, t' k} : Set K) = growthRate C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, growthRate C ({jInvariantFromQR Q R i, jInvariantFromQR Q R k} : Set F) ≤ growthRate C ({l i, l k} : Set K))

def OmegaVanishesOnFrame : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = CyclicIsogenyBounds.a l * s * δ l →
      δ s = -2 * CyclicIsogenyBounds.a l * r * s * δ l → δ r = -(1 / 2 + CyclicIsogenyBounds.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def OmegaBracketIdentity : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        monoElt (omega t l s r δ) (omega t l s r δ')

def FrameMatrixDetHalf : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (frameMatrix2 t s r).det = 1 / 2

def FrameMatrixQuadraticVector : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → frameApply t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def FrameMatrixDerivationFormula : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (frameMatrix2 t s r).map δ = δ l • (CyclicIsogenyBounds.M.legendreConnectionMatrix l * frameMatrix2 t s r) + frameMatrix2 t s r * adMatrix (omega t l s r δ)

def OmegaLinearInDerivation : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def OmegaSpanNeTop : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition → growthRate C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      omegaSpan C t l s r ≠ ⊤

def OmegaSpanDescends : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition →
      omegaSpan C t l s r = Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C)))

def ConstantPartBracketClosed : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition → ∀ u ∈ constantSolutions C t l s r, ∀ v ∈ constantSolutions C t l s r, bracketField u v ∈ constantSolutions C t l s r

def ConstantPartNeTop : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition → growthRate C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      constantSolutions C t l s r ≠ ⊤

def TraceBoundedConjugatesInSet : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition →
    omegaSpan C t l s r = Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ constantSolutions C t l s r, h i = q

def FinitenessStatement : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, bracketField u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def TwoPointDegreeBound : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (IsDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r IsDirectSumDecomposition →
    omegaSpan C t l s r = Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q)) → (∀ u ∈ constantSolutions C t l s r, u k = θ (u i)) →
          growthRate C ({t i, t k} : Set K) ≤ 1 ∧ growthRate C ({l i, l k} : Set K) ≤ 1

def MainStatement : Prop :=
  TrdegUnionSubadditive → AlgebraicUnionPreservesDegree → TrdegTowerFormula → TrdegBaseExtensionLe → TrdegInvariantUnderRelations → KrullDimEqTrdeg → DerivationExistsTranscendental → DerivationKillsAlgebraic → DerivationRankLeTrdeg → DerivationRestrictsToAdjoin → DerivationPreservesAlgebraicAdjoin → ConstantsPreservedFiniteExtension →
    RamanujanRootDerivative → LegendreFormFromRamanujan → FrameTrdegBound → DerivationProjectionNonzero → RamanujanToLegendreTransfer → OmegaVanishesOnFrame → OmegaBracketIdentity → FrameMatrixDetHalf → FrameMatrixQuadraticVector → FrameMatrixDerivationFormula → OmegaLinearInDerivation →
      OmegaSpanNeTop → OmegaSpanDescends → ConstantPartBracketClosed → ConstantPartNeTop → TraceBoundedConjugatesInSet → FinitenessStatement → TwoPointDegreeBound → ModularFiniteness.DifferentialModularRankDichotomy

theorem bracket_eq_rational_bracket (p q : Fin 3 → ℚ) : monoElt p q = ModularUnlikelyIntersections.I.monoElt p q := rfl

theorem bracket_basis_values : monoElt (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    monoElt (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    monoElt (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [monoElt]

example : Prop := CyclicIsogenyBounds.M.ConjugationEstimates ∧ CyclicIsogenyBounds.M.hCubeMul ∧ CyclicIsogenyBounds.G.UniqueDerivationLocalization ∧ CyclicIsogenyBounds.G.UniqueFiniteFieldDerivationExtension

end

end ModularFiniteness.S
