/- Reading edition
Shows that nondegeneracy of a two-entry vector of observables is equivalent to
nondegeneracy of their ordered pair.
-/

module
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_vec_iff_pair {Γ : Type} [Fintype Γ] {E₁ E₂ : SampleDomain → Γ} :
    (Uniform2 fun ω α => ![E₁, E₂] α ω) ↔ Uniform2 (pair2 E₁ E₂) :=
  nondegenerate_fin_two_iff_pair

end ZeroEstimates
