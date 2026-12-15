/- Reading edition
Shows that two filtrations in possibly different complete valued lattices share the same
associated invariant whenever their step valuations agree at every index.
-/

module

public import P.Auxiliary.F.FiltrationStepLimitsAndTranslation
public import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
public import P.Auxiliary.B.BlockProductsAndDimension
public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory ValuedLattice

theorem invariant_eq_of_val_step_eq {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {x : Filtration2 L} {y : Filtration2 L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.extendedGroupLaw = y.extendedGroupLaw :=
  Filtration2.extendedGroupLaw_eq_of_tendsto (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end ZeroEstimates
