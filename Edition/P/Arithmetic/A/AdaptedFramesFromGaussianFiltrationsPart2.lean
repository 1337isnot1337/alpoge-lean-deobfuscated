/- Reading edition
Derives the existence of adapted data for the frame spread predicate at every growth scale
from a Gaussian filtration model.
-/

import P.CoordinateModels.A.AdaptedGaussianFinitePlacesPart2
import P.CoordinateModels.S.SpreadPredicateForFramesPart2
import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.CoordinateModels.F.FinitePlaceDataConstruction

namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem adapted_of_gaussian_filtration (h : HasGaussianFiltrationModel) (R : GrowthScale) : Nonempty (IsAdapted2 frameSpreadPredicate R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := cone_input_of_imported_model m
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨C, hA⟩ := d.exists_degreeEstimates
  obtain ⟨S, -, -, hS⟩ := exists_levelWitness_eventually_spread d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end ArithmeticCore.G
