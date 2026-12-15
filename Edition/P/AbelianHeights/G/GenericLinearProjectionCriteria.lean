/- Reading edition
Defines polynomial projection fibers and local injectivity, then formulates sufficient
conditions involving generic linear projections, fiber cardinalities and primitive element
presentations.
-/

module
public import P.AbelianHeights.P.PerturbedThetaLocalStatements
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def linearProjectionCoordinates [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def projectionFiber (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def IsLocallyInjectiveProjection (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def IsFiniteIndependentProjection (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (fun j => eval x (coord j)) (x i) = 0

def PresentationFromFiberBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), IsFiniteIndependentProjection P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ projectionFiber P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (projectionFiber P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (projectionFiber P coord s).ncard ≤
        (projectionFiber P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : PrimitiveElementPresentation ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.IsGenericProjection P h ∧
        eval (𝒢.coordProjection2 p) 𝒢.additional_joint_input_proof ≠ 0

def FiberBoundFromLocalInjectivity : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), IsFiniteIndependentProjection P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ projectionFiber P coord (fun j => eval p (coord j)), IsLocallyInjectiveProjection P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (projectionFiber P coord s).ncard ≤
        (projectionFiber P coord (fun j => eval p (coord j))).ncard

def LocalParametrizationDimensionBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def GenericFiniteIndependentProjection : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
      ∀ᵐ a : Fin d → ι → ℂ, IsFiniteIndependentProjection P (linearProjectionCoordinates a)

def GenericFiberAvoidsOtherZeros : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ projectionFiber P (linearProjectionCoordinates a) (fun j => eval p (linearProjectionCoordinates a j)), eval x g = 0 →
        x = p

def GenericFiberLocalInjectivityAway : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ projectionFiber P (linearProjectionCoordinates a) (fun j => eval p (linearProjectionCoordinates a j)),
        q ≠ p → eval (𝒢.coordProjection2 q) 𝒢.additional_joint_input_proof ≠ 0 → IsLocallyInjectiveProjection P (linearProjectionCoordinates a) q

def GenericLocalInjectivityAtChart : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, IsLocallyInjectiveProjection P (linearProjectionCoordinates a) (Φ w₀)

def LinearProjectionCriteriaReduction : Prop :=
  PrimitivePresentationExists → PresentationFromFiberBound → FiberBoundFromLocalInjectivity →
    LocalParametrizationDimensionBound → GenericFiniteIndependentProjection → GenericFiberAvoidsOtherZeros → GenericFiberLocalInjectivityAway →
    GenericLocalInjectivityAtChart → SmoothPointPrimitivePresentation

end ArithmeticCore.AbelianHeights2
