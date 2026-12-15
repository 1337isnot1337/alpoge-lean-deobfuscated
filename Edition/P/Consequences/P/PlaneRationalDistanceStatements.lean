/- Reading edition
Defines propositions stating that large rational distance sets in the plane lie on a
circle or line up to a few exceptions, and how line and circle bounds combine.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

def cosphericalExceptionBound (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, HasRationalComplexDistances S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def cosphericalFromLineBound : Prop := ∀ B : ℕ, CollinearExtensionBound B → cosphericalExceptionBound (B + 7)

def lineOrCircleExceptionBound (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def combinedPlaneBound : Prop :=
  ∀ N B : ℕ, RationalDistanceStructureAt N → cosphericalExceptionBound B → lineOrCircleExceptionBound (N + B + 4)

end ArithmeticResults.HyperellipticHeights
