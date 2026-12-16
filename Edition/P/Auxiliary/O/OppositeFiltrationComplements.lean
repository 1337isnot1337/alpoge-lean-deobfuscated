/- Reading edition
For opposite filtrations x and x', if x has no atom at a, then x.step a and
x'.step (-a) are complementary subobjects via an idempotent endomorphism.
-/

module

public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R}

theorem isCompl_step_neg_of_opposite {x x' : M.F} (h : Filtration2.IsOpposite x x') {a : ℝ} (ha : x.marginalMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := exists_idempotent_of_opposite h a ha
  rw [← h₁, ← h₂]
  exact SubmoduleModel.Sub.isCompl_endoMap_one_sub he

end FiniteRankModel
end AuxiliaryTheory
