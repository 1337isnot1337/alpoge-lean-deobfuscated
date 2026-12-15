/- Reading edition
Defines quadratic sections compatible with a split branch configuration, the freeness
conditions on such configurations, and a slope bound used to state that a mean of local
bounds controls the curve invariant.
-/

import P.SurfaceInequalities.V.ValuativeIntersectionAndLatticeBounds
import P.Arithmetic.V.ValuationClustersAndDifferentialCriteria

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace)

def splitQuadraticSections : Set F := {η | η ∈ X.R 2 0 ∧ gaussSupNorm X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.CoordPolynomial β, ∃ a' ∈ M.CoordPolynomial β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.other4 β) * a'}

structure FreeSplitConfiguration : Prop where
  model : IsAdaptedModel X b M
  sub : P ⊆ S.nodeSupport2
  gen : ∀ β : S.ComponentPlace, ∃ s ∈ X.R 3 0, gaussSupNorm X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, gaussSupNorm X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def PolynomialEstimates {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace),
  FreeSplitConfiguration X b M P ∧ (2 * genus2 Ω F - 2) * drop (spanGauge b (splitQuadraticSections X b M P))
    (spanGauge b (splitQuadraticSections X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.branchLength β ≤ y + ε

def DifferentialFormCriterion : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ExtendsDerivation d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → derivationResidueSum C.X a η = 0) →
    ∀ φ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction φ → (∀ b, PolynomialEstimates L C.X b.1 ξ (φ b)) → C.twelveLambdaSubMeanDelta ≤ mean2 φ

end ArithmeticCore.BogomolovMiyaokaYauTheory
