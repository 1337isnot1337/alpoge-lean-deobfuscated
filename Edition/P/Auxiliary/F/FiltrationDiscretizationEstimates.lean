/- Reading edition
Discretizes filtrations on a δ-grid, controls support radius, finiteness and Riemann-sum
error of step integrals, and bounds distances under translation, means and centering.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem sum_Ioc_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem sum_Ioc_sub_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_succ, ih]; push_cast; ring_nf

theorem integral_sub_right_sum_bound {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (distBound2 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, sum_Ioc_succ,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (distBound2 t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem le_mul_ceil_div {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem grid_ceil_lt_add {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem SupportedIn.mono {x : Filtration2 L} {R R' : ℝ} (h : SupportedIn x R) (le : R ≤ R') : SupportedIn x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem SupportedIn.smul {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (ξ : ℝ≥0) : SupportedIn (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul2]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [zero_step] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_of_ne_zero hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem SupportedIn.truncate_eq_self {x : Filtration2 L} {R : ℝ≥0} (h : SupportedIn x R) : x.truncate2 R = x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_truncate]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem SupportedIn.norm_le_of_boundedBy {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (hR : 0 ≤ R) (hm : mass2 L ≤ 1) :
    norm2 x ≤ R := by
  nlinarith [normOf_nonneg x, norm_sq_le_of_step_bounds (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem discretize_step_le (x : Filtration2 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := by
  rw [step_discretize, zero_add, sub_zero]
  exact x.anti (le_mul_ceil_div hδ a)

theorem SupportedIn.discretize {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) :
    SupportedIn (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [step_discretize, zero_add, sub_zero]
  · exact h.low _ (by linarith [grid_ceil_lt_add hδ a])
  · exact h.high _ (by linarith [le_mul_ceil_div hδ a])

theorem SupportedIn.finite_range_discretize {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [step_discretize, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem SupportedIn.integral_discretize_eq_sum {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.discretize hδ
  rw [integral_eq_sum_ceil_grid hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [step_discretize, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [step_discretize, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem SupportedIn.integral_step_sub_sum_bound {x : Filtration2 L} {R φ ε δ : ℝ} (h : SupportedIn x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (distBound2 : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * mass2 L + 2 * K * ε) := by
  have hKDeltaNonneg : 0 ≤ (K : ℝ) * δ := by positivity
  have H := integral_sub_right_sum_bound hδ hφ
    (fun a b => (integrable_step_of_finite_range fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => val_mono (x.anti hab)) distBound2 (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold mass2
  gcongr
  exact sub_le_self _ (val_nonneg _)

theorem dist_translate_self (hm : mass2 L = 1) (x : Filtration2 L) (c : ℝ) : dist (x.translate2 c) x = |c| := by
  have hsq : dist (x.translate2 c) x ^ 2 = c ^ 2 := by
    rw [dist_sq_eq_integral_shiftOverlap, jointMeasure_translate_left, jointMeasure_self, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, distribution_univ, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_degree_sub_le_dist (hm : mass2 L = 1) (x y : Filtration2 L) : |x.mean2 - y.mean2| ≤ dist x y := by
  have : IsProbabilityMeasure (jointMeasure x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using jointMeasure_univ x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointMeasure x y) := (memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)
  have hDiffVarianceNonneg := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at hDiffVarianceNonneg
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_integral_shiftOverlap, degree_eq_integral_fst x y, degree_eq_integral_snd x y,
    ← integral_sub (integrable_fst x y) (integrable_snd x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at hDiffVarianceNonneg
  linarith

theorem dist_truncation_le2 (hm : mass2 L = 1) (x y : Filtration2 L) : dist x.center2 y.center2 ≤ 2 * dist x y := by
  have e : y.center2 = (y.translate2 (-x.mean2)).translate2 (x.mean2 - y.mean2) := by
    rw [translate2_translate2, Filtration2.center2]; ring_nf
  calc dist x.center2 y.center2 ≤ dist x.center2 (y.translate2 (-x.mean2)) + dist (y.translate2 (-x.mean2)) y.center2 :=
        dist_triangle _ _ _
    _ = dist x y + |x.mean2 - y.mean2| := by
        rw [Filtration2.center2, dist_translate_translate, e, dist_comm (y.translate2 (-x.mean2)), dist_translate_self hm]
    _ ≤ 2 * dist x y := by linarith [abs_degree_sub_le_dist hm x y]

end Filtration2
end AuxiliaryTheory
