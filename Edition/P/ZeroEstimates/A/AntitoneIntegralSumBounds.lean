/- Reading edition
Bounds integrals of antitone functions between uniform endpoint sums and establishes
elementary estimates for an auxiliary scale and its logarithm.
-/

module
public import Mathlib
public import P.ZeroEstimates.W.WeightedIterateProfileBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.AntitoneIntegralBounds

open ZeroEstimates.RectangleRepresentation MeasureTheory Set

theorem twelve_le_scale {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : (12 : ℝ) ≤ rectangleScale B₁ := by
  have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
  simp only [rectangleScale]
  push_cast
  linarith

theorem log_scale_factor_pos {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : 0 < profileHeightBound B₁ := by
  have := Real.log_pos (by linarith [twelve_le_scale hB₁] : (1 : ℝ) < rectangleScale B₁)
  unfold profileHeightBound
  linarith

theorem integral_bounds_of_antitone {f : ℝ → ℝ} (hf : Antitone f) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    h * f (x + h) ≤ ∫ c in x..x + h, f c ∧ ∫ c in x..x + h, f c ≤ h * f x := by
  have hle : x ≤ x + h := by linarith
  constructor
  · have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hf.intervalIntegrable (μ := MeasureTheory.volume))
      (fun c hc => hf hc.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  · have := intervalIntegral.integral_mono_on hle (hf.intervalIntegrable (μ := MeasureTheory.volume)) intervalIntegrable_const
      (fun c hc => hf hc.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this

theorem antitone_integral_grid_bounds {f : ℝ → ℝ} (hf : Antitone f) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h * ∑ k ∈ Finset.range n, f (((k + 1 : ℕ) : ℝ) * h) ≤ ∫ c in (0 : ℝ)..(n : ℝ) * h, f c ∧
      ∫ c in (0 : ℝ)..(n : ℝ) * h, f c ≤ h * ∑ k ∈ Finset.range n, f ((k : ℝ) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
    have hsplit : ∫ c in (0 : ℝ)..((n + 1 : ℕ) : ℝ) * h, f c =
        (∫ c in (0 : ℝ)..(n : ℝ) * h, f c) + ∫ c in (n : ℝ) * h..(n : ℝ) * h + h, f c := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := MeasureTheory.volume)) (hf.intervalIntegrable (μ := MeasureTheory.volume)), e1]
    obtain ⟨h1, h2⟩ := integral_bounds_of_antitone hf ((n : ℝ) * h) hh
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, e1]
    constructor <;> linarith [ih.1, ih.2]

theorem sum_Icc_one_eq_sum_range_succ2 (g : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 n, g a = ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end ZeroEstimates.AntitoneIntegralBounds
