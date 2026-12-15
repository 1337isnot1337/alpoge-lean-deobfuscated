/- Reading edition
States that each subvariety contains finitely many maximal weakly special subsets and
every weakly special subset lies in one of them.
-/

import P.PureShimura.L.LieDomainZilberPinkFormulation

set_option autoImplicit false
noncomputable section
namespace PureShimura2

def maximalAtypicalFinite : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ →
    FinitenessConditions L J₀ Γ ∧ ∀ V, Subvariety2 L J₀ Γ V → {Q | Maximal (fun S => IsSpecialSet L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, IsSpecialSet L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => IsSpecialSet L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end PureShimura2
