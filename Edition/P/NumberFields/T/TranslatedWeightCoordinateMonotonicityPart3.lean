/- Reading edition
Proves inclusion between translated weight submodules when the coordinate set grows and
the Witt coefficients agree through the prescribed depths.
-/

import P.NumberFields.N.NormalizedDimensionAndLocalityAxiomsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TranslatedAboveMono

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem indicator_weight_mono_of_subset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicatorWeight2 T l ≤ indicatorWeight2 T' l := by
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem translated_weight_above_mono {dep : ι → ℕ} {y : CoordinateFamily p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    translatedWeightAbove dep K y ω θ ≤ translatedWeightAbove dep K y ω' θ :=
  fun _ hQ => mem_weight_gt_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_gt_iff.1 hQ a ha) (indexWeight_mono h a)

theorem translated_weight_above_congr [Fintype ι] {dep : ι → ℕ} {y y' : CoordinateFamily p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    translatedWeightAbove dep K y (indicatorWeight2 T) θ = translatedWeightAbove dep K y' (indicatorWeight2 T) θ := by
  refine vanishing_eq_of_truncate_eq fun l hl => AdditionPullback.truncate_eq_iff_coeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [indicatorWeight2, h'])

end TranslatedAboveMono

open TranslatedAboveMono in
theorem translated_above_mono_holds : TranslatedAboveMono := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [translated_weight_above_congr h]
  exact translated_weight_above_mono (indicator_weight_mono_of_subset hT)

end ArithmeticCore.NumberFields.PrimeSelectionBound
