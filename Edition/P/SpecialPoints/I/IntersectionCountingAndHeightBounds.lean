/- Reading edition
Defines bounded families of cut-out subsets and intersection bounds controlling maximal
special subsets and atypical intersections, then states these bounds hold with an
Ackermann-type constant.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def boundedFamily (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, CutOutInWeight2 L J₀ Γ C Z ∧ Comp2 L J₀ Γ W Z

def intersectionBounds (C : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight2 L J₀ Γ δ V →
  boundedFamily L J₀ Γ (C δ) {Q | Maximal (fun S => IsSpecialSet L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, Subvariety2 L J₀ Γ V → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, boundedFamily L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, IsSpecialSet L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, IsSpecialSet L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, act2 γ J ∈ F)

def CountingAndHeightBounds : Prop := ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ periodPoints2 L → Small2 L s → Index2 L J₀ Γ s → intersectionBounds L J₀ Γ fun δ => ack 22 (δ + s + 1)

end PureShimuraBounds2
