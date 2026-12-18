/- Reading edition
Bundles general type statements on ratio generation, subfield and embedding counts,
uniform vanishing, covering, counting and height bounds into three combined propositions.
-/

import P.UniformPoints.S.SubfieldAndEmbeddingCountStatements
import P.UniformPoints.C.CurveAndNumberFieldHeightBounds

set_option autoImplicit false
namespace UniformPoints2.GeneralPosition2
open MvPolynomial IntermediateField Coordinates4 GT ArithmeticBackground Set NumberField Module Height
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)
open PartialHomomorphisms (genus2)

def Bounded2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds2.FinitenessOverClosure k K → GeneralType2 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
def RegularSubfieldCount : Prop := ForAllPresentedExtensions fun _ B k L _ _ _ => {W : IntermediateField k L | GeneralType2 k W}.encard ≤ B
def FiniteGeneralTypeEmbeddings : Prop := ForAllPresentedExtensions fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType2 k W → ENat.card (W →ₐ[k] L) ≤ B
def Uniform3 : Prop := Uniformly2 fun _ B K X => (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e X) → PointsInBoundedHypersurface B K X
def Lang2 : Prop := Uniformly2 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 B Z ∧ ∀ e, ¬ UniformBounds2.GeneralPosition2.Dominates2 e Z
def Count2 : Prop := Uniformly2 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType2 k (adjoin k (range ξ))) → (points2 K X).encard ≤ B
def Hyperbolic2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → CutOutInWeight2 σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType2 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [OneVariableFunctionField k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, indexWeight k (y i) ≤ G σ * (genus2 k E - 1)
def IsAdapted (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → GeneralType2 k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def FunctionFieldHeightBound : Prop := IsAdapted fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [OneVariableFunctionField k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, indexWeight k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, indexWeight k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, indexWeight k (y i) ≤ B * (H + genus2 k E)
def NumberFieldHeightBound : Prop := IsAdapted fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def MainResults3 : Prop := Bounded2 ∧ RegularSubfieldCount ∧ FiniteGeneralTypeEmbeddings
def PointBounds2 : Prop := Uniform3 ∧ Lang2 ∧ Count2
def EffectiveMixedShimuraModelForm : Prop := Hyperbolic2 ∧ FunctionFieldHeightBound ∧ NumberFieldHeightBound
end UniformPoints2.GeneralPosition2
