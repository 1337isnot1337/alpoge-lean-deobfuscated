/- Reading edition
Combines rational place facts, completeness, dual, form-height and representation inputs
with a growth function and an explicit inequality. The result is the final two-variety
consequence.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.A.AtlasHeightErrorTransfer
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.Complete2.IdealSheafHeightBounds ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace FinalReduction

theorem uniform_of_explicit_tower_bounds (hL : ProductFormulaProperties) (hFiniteAtlas2 : Complete2.FiniteAtlasExistence) (hBigDivisor2 : BigDivisorIsBigBy) (hTraceSelect : DualBasisAndAlgebraicRelations)
    (hKaehlerRank2 : KaehlerRankEqDim) (hDetPairing2 : DetPairingExists) (hAdjoinBounded2 : AdjoinBoundedValues) (hLocalWeil : Complete2.LocalWeilEquationBound)
    (hGenericProper : GenericProperClosedFacts) (hIdealSupport : IdealSupportAndGenerators) (hEstimateAux14 : IdealSheafHeightBounds.LocalWeilEquationBound) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (hAtlasBound3 : AtlasCoordinateBound G₀)
    (hE : ParameterizedAtlasPlaceBound (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    GlobalHeightInequality3 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := IdealAtlasToHeightTransfer.finite_bddAbove hL hFiniteAtlas2 hBigDivisor2 hTraceSelect hKaehlerRank2 hDetPairing2 hAdjoinBounded2 hLocalWeil hGenericProper hIdealSupport hEstimateAux14 hAtlasBound3
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, hFibreInterp, hZProp⟩ := hg {B}
  refine ⟨B, Z, hFibreInterp, fun lK lA hYAux hLocW hLMem hlAux hYBound hLProductBound => ?_⟩
  obtain ⟨C, hC⟩ := hZProp lK lA hYAux hLocW hLMem hlAux hYBound hLProductBound
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hRatioNonneg := div_nonneg (log_abs_discr_nonneg36 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have hCLe := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu hRatioNonneg))
  rw [he, add_mul]
  linarith

end FinalReduction

theorem final_reduction : FinalReduction :=
  fun hL hFiniteAtlas2 hBigDivisor2 hTraceSelect hKaehlerRank2 hDetPairing2 hAdjoinBounded2 hLocalWeil hGenericProper hIdealSupport hEstimateAux14 _ hAtlasBound3 h =>
    FinalReduction.uniform_of_explicit_tower_bounds hL hFiniteAtlas2 hBigDivisor2 hTraceSelect hKaehlerRank2 hDetPairing2 hAdjoinBounded2 hLocalWeil hGenericProper hIdealSupport hEstimateAux14 (E := atlasTowerBound) hAtlasBound3 h

end ArithmeticCore.ExplicitTowerBounds
