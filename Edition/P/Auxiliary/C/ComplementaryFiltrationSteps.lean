/- Reading edition
Shows that steps at opposite levels of suitably related filtrations are complementary when
the first distribution has no atom at the chosen level.
-/

module

public import P.Auxiliary.E.EndomorphismImagesOfSubobjects

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R}

theorem isCompl_step_one_sub_ceil {x x' : M.F} (h : Filtration2.IsOpposite x x') {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.isCompl_step_of_no_atom ha
end FiniteRankModel
end AuxiliaryTheory
