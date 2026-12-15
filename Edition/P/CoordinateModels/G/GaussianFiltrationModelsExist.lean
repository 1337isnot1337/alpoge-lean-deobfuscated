/- Reading edition
Combines a Gaussian filtration model with eventual spreading of level witnesses to
construct adapted data for every growth scale, concluding that models exist for the
frame-spread predicate.
-/

module

public import P.CoordinateModels.S.SpreadPredicateForFramesPart2
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.CoordinateModels.H.HeightModelDataPackage
import P.CoordinateModels.F.FinitePlaceDataConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

private theorem nonempty_frame_spread_model (h : HasGaussianFiltrationModel) (R : GrowthScale) : Nonempty (IsAdapted2 frameSpreadPredicate R) := by
  obtain ⟨A⟩ := cone_input_of_imported_model h.some
  obtain ⟨C, hC⟩ := (degreeTheory_nonempty A).some.exists_degreeEstimates
  obtain ⟨S, -, -, hS⟩ := exists_levelWitness_eventually_spread _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem frame_spread_of_gaussian_filtration (h : HasGaussianFiltrationModel) : ModelsExist frameSpreadPredicate :=
  witt_geometry_of_adapted_places fun R _ => nonempty_frame_spread_model h R

end AuxiliaryTheory.CoordinateModels
