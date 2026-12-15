/- Reading edition
Proves that forming coordinatewise power submodules commutes with assembling a family of
unit-indexed submodules into the stacked product system.
-/

module

public import P.Auxiliary.G.GeneratedSubspaceNormalForm

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.Ultralimit2
universe u
open SubmoduleModel
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

theorem piSub_pow (S : ∀ i, (M i).Sub Unit) : piSub (fun i => (S i).pow ι) = (piSub S).pow ι := by
  apply Subtype.ext
  ext x
  rw [mem_piSub]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact mem_piSub.2 fun i => h i j
  · intro h i j
    exact mem_piSub.1 (h j) i

end AuxiliaryTheory.Ultralimit2
