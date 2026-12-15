/- Reading edition
Proves that for opposite filtrations, at a value carrying no atom, the step at a and the
opposite step at −a are complementary subobjects.
-/

module

public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R}

theorem isCompl_step_one_sub_ceil {x x' : M.F} (h : Filtration2.IsOpposite x x') {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := exists_idempotent_of_opposite h a ha
  rw [← h₁, ← h₂]
  exact SubmoduleModel.Sub.isCompl_endoMap_one_sub he

end FiniteRankModel
end AuxiliaryTheory
