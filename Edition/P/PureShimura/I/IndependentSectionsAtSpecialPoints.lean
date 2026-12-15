/- Reading edition
States that for arithmetic subgroups containing a principal congruence level there is
separating form data making every zero-dimensional special point defined over a finite
extension.
-/

import P.PureShimura.A.AtypicalIntersectionMainConclusions

set_option autoImplicit false
noncomputable section
namespace PureShimura2

def QuotientClosure : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ → 0 < M →
    (∀ γ, IsAut2 L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : SeparatingForms L J₀ Γ, ∀ S, IsSpecialSet L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.IsDefinedOverDegree ∅ d J

end PureShimura2
