/- Reading edition
Defines valuation subrings attached to places and components, compatibility conditions for
local generators, component divisors and degrees, normalized section sizes and integral
sections.
-/

import P.SurfaceInequalities.V.ValuativeIntersectionAndLatticeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def IsUnitBounded (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def placeValuationSubring (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.OrderAtLeast3 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (G : S.ComponentPlace → F)

def componentPlaceValuationSubring (β : S.ComponentPlace) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.OrderAtLeast3 0 (M.red β.1 f)

structure CompatibleLocalGenerators : Prop where
  ne : ∀ β, G β ≠ 0
  other4 : ∀ β, G (S.other4 β) / G β ∈ M.CoordPolynomial β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : Place5 Ω F | x.order3 (G (M.sp x)) ≠ 0}.Finite

def negativeWeightDivisor : Divisor2 Ω F := .ofFunctionOrZero fun x => -x.order3 (G (M.sp x))

def componentDivisor (i : S.ι) : Divisor2 L (S.K i) := .ofFunctionOrZero fun P => -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩)

def componentDegree (i : S.ι) : ℤ := (componentDivisor M G i).indexWeight

def componentGeneratorSize (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def normalizedSectionSize (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / componentGeneratorSize M G i

def integralSections : Set F := {φ | ∀ β, φ / G β ∈ M.CoordPolynomial β}

def DegreeExceedsGenus (T : Set S.ι) : Prop :=
  S.DisjointSupport T ∧ (∀ i ∈ T, 2 * (genus2 L (S.K i) : ℤ) - 2 < componentDegree M G i) ∧ ∀ i ∉ T, S.d i < componentDegree M G i

def ValuationCoordinateIntegral (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.CoordPolynomial β ∨ u⁻¹ ∈ M.CoordPolynomial β

end Model

structure ModelFamily (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : NormalizedPlace L t → NodalConfiguration L
  M : ∀ b, GaussianRayAgreement Ω F (S b)

structure AdmissibleFamily2 {t : Ω} (𝒜 : ModelFamily L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, IsPreModel b.1 (𝒜.M b)
  hValid15 : ∀ b, ValuationCoordinateIntegral (𝒜.M b) Φ
  flat : AlmostEverywhereOnPlaces fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, IsGaussValuation2 b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).ComponentPlace,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).nodeSupport2, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end ArithmeticCore.BogomolovMiyaokaYauTheory
