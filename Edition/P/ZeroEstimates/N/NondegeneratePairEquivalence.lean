/- Reading edition
Shows that nondegeneracy of the two-entry family assembled from maps E1 and E2 is
equivalent to nondegeneracy of their paired map.
-/

module
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_vec_iff_pair {Γ : Type} [Fintype Γ] {E₁ E₂ : SampleDomain → Γ} :
    (Uniform2 fun ω α => ![E₁, E₂] α ω) ↔ Uniform2 (pair2 E₁ E₂) :=
  nondegenerate_fin_two_iff_pair

end ZeroEstimates
