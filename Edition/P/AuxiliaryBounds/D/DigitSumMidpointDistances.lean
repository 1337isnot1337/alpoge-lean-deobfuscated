/- Reading edition
Proves monotonicity of decreasing profiles in length, midpoint squared-gap identities, a
midpoint characterization in complete CAT(0) spaces, and an exact squared distance formula
for paired digit sums.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.MidpointGeometry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

theorem isDecreasingProfile_mono2 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (h : n ≤ n') : IsDecreasingProfile n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem sq_sub_min_midpoint (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem sq_sub_max_midpoint (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem midpoint_eq_of_dist_sq {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have hMidpoint := dist_sq_interp_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at hMidpoint
  have hsq : dist z (interp x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (interp x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}

theorem dist_sq_digitSum_pair {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (ha' : IsDecreasingProfile n a') (hc : IsDecreasingProfile n c)
    (hc' : IsDecreasingProfile n c') {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) :
    dist (layeredDigitSum S n a E₁ ⊞₂ layeredDigitSum S n c E₂) (layeredDigitSum S n a' E₁ ⊞₂ layeredDigitSum S n c' E₂) ^ 2 =
      logDistanceSq2 p n a a' + logDistanceSq2 p n c c' := by
  have h₁ : Uniform2 E₁ := hE.of_pair_left
  have h₂ : Uniform2 E₂ := hE.snd
  have f₁ := S.generator_cone_flat_polar_and_fixed (n := n) h₁
  have f₂ := S.generator_cone_flat_polar_and_fixed (n := n) h₂
  have m₁ := layered_digit_sum_mem_cone S (E := E₁) ha
  have m₁' := layered_digit_sum_mem_cone S (E := E₁) ha'
  have m₂ := layered_digit_sum_mem_cone S (E := E₂) hc
  have m₂' := layered_digit_sum_mem_cone S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := indep_product_formulas (Uniform2.linear_independent_of_cover hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, dist_sq_layered_digit_sum S ha ha' h₁, dist_sq_layered_digit_sum S hc hc' h₂]

end ZeroEstimates.Cone.MidpointGeometry
