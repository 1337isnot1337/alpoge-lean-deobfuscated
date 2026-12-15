/- Reading edition
Proves closure of decreasing profiles under addition and expresses squared distance
between paired cones as the sum of two squared profile distances.
-/

module
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConeStabilizerFixedSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem isDecreasingProfile_add2 (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨hA2, ⟨A, hA⟩, hALower, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, hBBound, hProductEstimate⟩ := hb
  refine ⟨fun m => (hA2 m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hALower m μ) (hBBound m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, hProductEstimate m hm, add_zero]

theorem dist_sq_shiftedStep_eq (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (pairedCone S n a c E₁ E₂ v) (pairedCone S n b e E₁ E₂ v) ^ 2 = logDistanceSq2 p n a b + logDistanceSq2 p n c e := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  have h1 := Uniform2.of_pair_left hl
  have h2 := Uniform2.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) => ((S.generator_cone_flat_polar_and_fixed h1).2 _ (layered_digit_sum_mem_cone S (E := projectiveForm E₁ E₂ v) hx)).2
  have hAuxBound := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) => ((S.generator_cone_flat_polar_and_fixed h2).2 _ (layered_digit_sum_mem_cone S (E := projectiveCompanion E₁ E₂ v) hx)).2
  have hsum : InFixedPolar (layeredDigitSum S n a (projectiveForm E₁ E₂ v) ⊞₂ layeredDigitSum S n b (projectiveForm E₁ E₂ v)) := by
    rw [← weighted_sum_add S ha hb h1]
    exact (equivariant_polar_layered_digit_sum S (isDecreasingProfile_add2 ha hb)).outputNode _ h1
  obtain ⟨hd, -, -⟩ := indep_product_formulas (Uniform2.linear_independent_of_cover hl) ((equivariant_polar_layered_digit_sum S ha).outputNode _ h1) ((equivariant_polar_layered_digit_sum S hb).outputNode _ h1) hsum
    (fx ha) (fx hb) (hAuxBound hc) (hAuxBound he)
  simp only [pairedCone, component2]
  rw [hd, dist_sq_layered_digit_sum S ha hb h1, dist_sq_layered_digit_sum S hc he h2]

end ZeroEstimates.Cone.WindowPartition
