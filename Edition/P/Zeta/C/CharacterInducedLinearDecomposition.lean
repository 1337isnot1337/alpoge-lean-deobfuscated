/- Reading edition
Proves that the character of every finite-dimensional complex representation of a finite
group is an integer linear combination of characters induced from one-dimensional subgroup
characters.
-/

module

public import P.Zeta.Q.QuasiElementaryMonomialCharacters
public import P.Zeta.I.InducedCharacterProjectionIdentity
public import P.Zeta.T.TrivialCharacterInductionSpan

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem character_eq_int_sum_induced : monomialDecomposition := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := exists_inducedTrivial_combination_eq_one G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * inducedFunction2 (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * inducedCharacter (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← character_mul_induced_one]
          ring
  have hc : isIntCombInducedLinear ρ.character := by
    have : isIntCombInducedLinear (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * inducedFunction2 (H i) (fun h => ρ.character (h : G)) g) := by
      refine isIntCombInducedLinear.finset_sum22 _ _ fun i _ => isIntCombInducedLinear.intCast_mul5 _ (isIntCombInducedLinear.inducedFunction2 (H i) ?_)
      exact character_monomial_of_quasiElementary (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end ZetaTheory
