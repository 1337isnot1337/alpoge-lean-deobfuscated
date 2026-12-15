/- Reading edition
Shows the modular polynomial is monic, has degree equal to the number of Hecke
representatives, and is invariant under the SL(2, ℤ) action on τ.
-/

module

public import P.AdditionalResults.M.ModularPolynomialDefinition
public import P.AdditionalResults.H.HeckeRepresentativeMembership
public import P.AdditionalResults.H.HeckeRepsPermutedBySL2
public import P.AdditionalResults.M.ModularJInvariantTransformation

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem modularPoly_monic (m : ℕ) (τ : ℍ) : (modularPoly m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem natDegree_modularPoly (m : ℕ) (τ : ℍ) :
    (modularPoly m τ).natDegree = (heckeReps m).card := by
  rw [modularPoly, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem modularPoly_smul_invariant (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    modularPoly m (γ • τ) = modularPoly m τ := by
  obtain ⟨e, he⟩ := exists_perm_heckeReps_smul m γ
  rw [modularPoly, modularPoly, ← Finset.prod_coe_sort (heckeReps m),
    ← Finset.prod_coe_sort (heckeReps m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, jInvariant_smul]

end ModularInvariant
