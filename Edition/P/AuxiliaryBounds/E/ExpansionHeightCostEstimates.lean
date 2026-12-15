/- Reading edition
Defines height costs for expansion data and proves their nonnegativity, monotonicity in
the coefficient, additivity and comparison with a radius-weighted height bound.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def expansionHeightCost {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) : ℝ :=
  ∑ v, h.negativeDegreeIntegral (E.z v) + ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) +
    ((E.degree2 : ℝ) + 1) * Real.log Hp

def scaledExpansionCost (c : ℝ) {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) : ℝ :=
  c * ((E.degree2 : ℝ) + 1) * (∑ v, h.negativeDegreeIntegral (E.z v) +
    ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) + ((E.degree2 : ℝ) + 1) * Real.log Hp)

def expansionHeightBound (c : ℝ) {k : ℕ} (E : h.ExpansionData k) : ℝ :=
  ∑ v, h.negativeDegreeIntegral (E.z v) + c * ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))

theorem sum_expansion_heights_nonneg {k : ℕ} (E : h.ExpansionData k) : 0 ≤ ∑ v, h.negativeDegreeIntegral (E.z v) :=
  Finset.sum_nonneg fun v _ => h.height_nonneg30 (E.fin v)

theorem expansion_log_factor_nonneg {k : ℕ} (E : h.ExpansionData k) : 0 ≤ Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  nlinarith

theorem jacobianBracket_nonneg {k : ℕ} (E : h.ExpansionData k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ expansionHeightCost h E Hp := by
  have h0 := sum_expansion_heights_nonneg h E
  have h1 := expansion_log_factor_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  unfold expansionHeightCost
  positivity

theorem scaledExpansionCost_eq_mul_bracket (c : ℝ) {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) :
    scaledExpansionCost h c E Hp = c * ((E.degree2 : ℝ) + 1) * expansionHeightCost h E Hp := rfl

theorem scaledExpansionCost_mono_coeff {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.ExpansionData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    scaledExpansionCost h c E Hp ≤ scaledExpansionCost h c' E Hp := by
  rw [scaledExpansionCost_eq_mul_bracket, scaledExpansionCost_eq_mul_bracket]
  have := jacobianBracket_nonneg h E hHp
  have h3 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have : 0 ≤ ((E.degree2 : ℝ) + 1) * expansionHeightCost h E Hp := by positivity
  nlinarith

theorem scaledExpansionCost_one_le {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.ExpansionData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    scaledExpansionCost h c E 1 ≤ scaledExpansionCost h c E Hp := by
  rw [scaledExpansionCost_eq_mul_bracket, scaledExpansionCost_eq_mul_bracket]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have : expansionHeightCost h E 1 ≤ expansionHeightCost h E Hp := by
    unfold expansionHeightCost
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.degree2 : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem scaledExpansionCost_add_coeff (c c' : ℝ) {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ) :
    scaledExpansionCost h c E Hp + scaledExpansionCost h c' E Hp = scaledExpansionCost h (c + c') E Hp := by
  rw [scaledExpansionCost_eq_mul_bracket, scaledExpansionCost_eq_mul_bracket, scaledExpansionCost_eq_mul_bracket]; ring

theorem mul_heightBound_le_scaledCost {c : ℝ} {k : ℕ} (E : h.ExpansionData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.degree2 : ℝ) + 1) * expansionHeightBound h c E ≤ scaledExpansionCost h (2 * max 1 c) E Hp := by
  rw [scaledExpansionCost_eq_mul_bracket]
  have h0 := sum_expansion_heights_nonneg h E
  have h1 := expansion_log_factor_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have hCLeMax : c ≤ max 1 c := le_max_right _ _
  have hg : expansionHeightBound h c E ≤ max 1 c * expansionHeightCost h E Hp := by
    unfold expansionHeightBound expansionHeightCost
    have a1 : ∑ v, h.negativeDegreeIntegral (E.z v) ≤ max 1 c * ∑ v, h.negativeDegreeIntegral (E.z v) := by nlinarith
    have a2 : c * ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) ≤
        max 1 c * (((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))) := by
      have : 0 ≤ ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.degree2 : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := jacobianBracket_nonneg h E hHp
  have hg0 : 0 ≤ expansionHeightBound h c E ∨ expansionHeightBound h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.degree2 : ℝ) + 1) * expansionHeightBound h c E ≤ (2 * ((E.degree2 : ℝ) + 1)) * expansionHeightBound h c E := by nlinarith
      _ ≤ (2 * ((E.degree2 : ℝ) + 1)) * (max 1 c * expansionHeightCost h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.degree2 : ℝ) + 1) * expansionHeightCost h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.degree2 : ℝ) + 1) * expansionHeightCost h E Hp := by positivity
    nlinarith

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
