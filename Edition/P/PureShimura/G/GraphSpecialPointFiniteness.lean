/- Reading edition
States finiteness of bounded-degree graph special points up to Γ, uniform counts of
maximal weakly special subsets and an atypical covering for graph-meeting strata.
-/

import P.PureShimura.A.AtypicalIntersectionMainConclusions

set_option autoImplicit false
noncomputable section
namespace PureShimura2

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def FiniteGraphPointOrbits : Prop :=
  ∀ (c : SeparatingForms L J₀ Γ) s d, ∀ P ∈ hermitianDomain2 L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ graphSpecialPoints L L P, c.IsDefinedOverDegree s d J → ∃ γ ∈ Γ, act2 γ J ∈ F

def UniformMaximalSpecialCount : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, DefinedByLowDegreeForms L J₀ Γ δ V → {Q | Maximal (fun S => IsSpecialSet L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, Subvariety2 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, IsSpecialSet L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, act2 γ J ∈ F

def GraphAtypicalCovering : Prop :=
  ∀ (m : ℕ) (L' : LieLattice2 m), ∀ P ∈ periodPoints2 L', ∀ V S, Subvariety2 L J₀ Γ V → IsLeast {S | IsWeaklySpecial L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, Closed2 L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, IsWeaklySpecial L J₀ Γ T → (T ∩ graphSpecialPoints L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def FinitenessConclusions : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ →
    FiniteGraphPointOrbits L J₀ Γ ∧ UniformMaximalSpecialCount L J₀ Γ ∧ GraphAtypicalCovering L J₀ Γ

end PureShimura2
