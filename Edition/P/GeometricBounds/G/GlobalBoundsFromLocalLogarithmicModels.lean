/- Reading edition
Combines compact bounds with logarithmic estimates near finitely many points and infinity
to bound the difference between a function and its explicit logarithmic model.
-/

import P.GeometricBounds.A.AnalyticAndAlgebraicEstimateDependencies

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.FiberLogarithmicEstimates
open Hyperbolic2 (ComplexVec normSq2)

private theorem exists_pos_radius_of_eventually_punctured {q : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), q t) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < η → q t := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  exact ⟨η, hη, fun t h₀ ht => h (by rwa [dist_zero_right]) h₀⟩

private theorem eventually_abs_bounded_of_continuous {f g : ℂ → ℝ} (hg : ContinuousAt g 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ), |f t| ≤ c := by
  refine ⟨|g 0| + 1, ?_⟩
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (hg.abs.eventually_le_const (lt_add_one _))] with t h₁ h₂
  rwa [h₁]

theorem bounded_off_finite_of_local_bounds {Z : Set ℂ} (hDataZ : Z.Finite) {F : ℂ → ℝ}
    (hK : ∀ K, IsCompact K → Disjoint K Z → ∃ c, ∀ z ∈ K, |F z| ≤ c)
    (hb : ∀ b ∈ Z, ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ), |F (b + t)| ≤ c) (hi : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ), |F t⁻¹| ≤ c) :
    ∃ c, ∀ z ∉ Z, |F z| ≤ c := by
  have hb' : ∀ b ∈ Z, ∃ c η : ℝ, 0 < η ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < η → |F (b + t)| ≤ c := fun b h => by
    obtain ⟨c, hc⟩ := hb b h
    exact ⟨c, exists_pos_radius_of_eventually_punctured hc⟩
  choose! c η hη hc using hb'
  obtain ⟨c₀, hi⟩ := hi
  obtain ⟨scale, hScalePos, hi⟩ := exists_pos_radius_of_eventually_punctured hi
  obtain ⟨c₁, hc₁⟩ := hK (closedBall 0 scale⁻¹ \ ⋃ b ∈ Z, ball b (η b))
    ((isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball))
    (Set.disjoint_left.2 fun z hz hzMem => hz.2 (mem_biUnion hzMem (mem_ball_self (hη z hzMem))))
  obtain ⟨c₂, hc₂⟩ := (hDataZ.image c).bddAbove
  refine ⟨max c₀ (max c₁ c₂), fun z hz => ?_⟩
  by_cases h₁ : z ∈ closedBall (0 : ℂ) scale⁻¹
  · by_cases h₂ : z ∈ ⋃ b ∈ Z, ball b (η b)
    · obtain ⟨b, hbMem25, hzb⟩ := mem_iUnion₂.1 h₂
      have h := hc b hbMem25 (z - b) (sub_ne_zero.2 fun h => hz (h ▸ hbMem25)) (mem_ball_iff_norm.1 hzb)
      rw [add_sub_cancel] at h
      exact h.trans (le_max_of_le_right (le_max_of_le_right (hc₂ (mem_image_of_mem c hbMem25))))
    · exact (hc₁ z ⟨h₁, h₂⟩).trans (le_max_of_le_right (le_max_left _ _))
  · rw [mem_closedBall_zero_iff, not_le] at h₁
    have hz₀ : 0 < ‖z‖ := (inv_pos.2 hScalePos).trans h₁
    have h := hi z⁻¹ (inv_ne_zero (norm_pos_iff.1 hz₀)) (by rwa [norm_inv, inv_lt_comm₀ hz₀ hScalePos])
    rw [inv_inv] at h
    exact h.trans (le_max_left _ _)

theorem log_model_bound_at_finite (a : ℂ →₀ ℝ) (δ : ℝ) (b : ℂ) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |(a.sum fun β r => r * Real.log (‖b + t - β‖ ^ 2)) + δ * Real.log (1 + ‖b + t‖ ^ 2) -
      a b * Real.log (‖t‖ ^ 2)| ≤ c := by
  refine eventually_abs_bounded_of_continuous (g := fun t => ∑ β ∈ a.support.erase b,
    a β * Real.log (‖b + t - β‖ ^ 2) + δ * Real.log (1 + ‖b + t‖ ^ 2)) ?_ (Eventually.of_forall fun t => ?_)
  · refine ContinuousAt.add (tendsto_finsetSum _ fun β hβ => ContinuousAt.mul continuousAt_const ?_)
      (continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity)))
    refine ContinuousAt.log (by fun_prop) (pow_ne_zero _ (norm_ne_zero_iff.2 ?_))
    rw [add_zero]
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hβ).symm
  · rw [Finsupp.sum]
    by_cases hb : b ∈ a.support
    · rw [← Finset.add_sum_erase _ _ hb, add_sub_cancel_left]
      ring
    · rw [Finset.erase_eq_of_notMem hb, Finsupp.notMem_support_iff.1 hb]
      ring

theorem log_model_bound_at_infinity (a : ℂ →₀ ℝ) (δ : ℝ) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |(a.sum fun β r => r * Real.log (‖t⁻¹ - β‖ ^ 2)) + δ * Real.log (1 + ‖t⁻¹‖ ^ 2) +
      (δ + a.sum fun _ r => r) * Real.log (‖t‖ ^ 2)| ≤ c := by
  refine eventually_abs_bounded_of_continuous (g := fun t => ∑ β ∈ a.support,
    a β * Real.log (‖1 - β * t‖ ^ 2) + δ * Real.log (‖t‖ ^ 2 + 1)) ?_ ?_
  · exact ContinuousAt.add (tendsto_finsetSum _ fun β _ => ContinuousAt.mul continuousAt_const
      (ContinuousAt.log (by fun_prop) (by simp)))
      (continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity)))
  have hEventNe : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ β ∈ a.support, 1 - β * t ≠ 0 :=
    (eventually_all_finset _).2 fun β _ => ContinuousAt.eventually_ne (by fun_prop) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hEventNe, self_mem_nhdsWithin] with t ht (h₀ : t ≠ 0)
  have hn : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h₀)
  have h₁ : ∀ β ∈ a.support, a β * Real.log (‖1 - β * t‖ ^ 2) =
      a β * Real.log (‖t⁻¹ - β‖ ^ 2) + a β * Real.log (‖t‖ ^ 2) := fun β hβ => by
    have e : 1 - β * t = (t⁻¹ - β) * t := by field_simp
    have hInvSubNe : t⁻¹ - β ≠ 0 := fun h => ht β hβ (by rw [e, h, zero_mul])
    rw [e, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hInvSubNe)) hn, mul_add]
  have h₂ : Real.log (‖t‖ ^ 2 + 1) = Real.log (1 + ‖t⁻¹‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
    rw [← Real.log_mul (by positivity) hn, norm_inv, inv_pow, add_mul, inv_mul_cancel₀ hn, one_mul]
  rw [Finset.sum_congr rfl h₁, h₂, Finset.sum_add_distrib, ← Finset.sum_mul, Finsupp.sum, Finsupp.sum]
  ring

theorem bounded_sub_log_model (a : ℂ →₀ ℝ) (δ : ℝ) {Z : Set ℂ} (hDataZ : Z.Finite) (ha : (a.support : Set ℂ) ⊆ Z)
    {F : ℂ → ℝ} (hK : ∀ K, IsCompact K → Disjoint K Z → ∃ c, ∀ z ∈ K, |F z| ≤ c)
    (hb : ∀ b ∈ Z, ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ), |F (b + t) - a b * Real.log (‖t‖ ^ 2)| ≤ c)
    (hi : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ), |F t⁻¹ + (δ + a.sum fun _ r => r) * Real.log (‖t‖ ^ 2)| ≤ c) :
    ∃ c, ∀ z ∉ Z, |F z - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  refine bounded_off_finite_of_local_bounds hDataZ (F := fun z => F z - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
    δ * Real.log (1 + ‖z‖ ^ 2)) (fun K hKc hKSub => ?_) (fun b hbMem25 => ?_) ?_
  · obtain ⟨c, hc⟩ := hK K hKc hKSub
    have hcont : ContinuousOn (fun z : ℂ => (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) +
        δ * Real.log (1 + ‖z‖ ^ 2)) K := by
      refine ContinuousOn.add (continuousOn_finsetSum _ fun β hβ => continuousOn_const.mul ?_)
        (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z _ => by positivity))
      refine ContinuousOn.log (by fun_prop) fun z hz => pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 ?_))
      rintro rfl
      exact Set.disjoint_left.1 hKSub hz (ha hβ)
    obtain ⟨c', hc'⟩ := hKc.exists_bound_of_continuousOn hcont
    refine ⟨c + c', fun z hz => ?_⟩
    have h₁ := abs_le.1 (hc z hz)
    have h₂ := abs_le.1 (hc' z hz)
    exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  · obtain ⟨c, hc⟩ := hb b hbMem25
    obtain ⟨c', hc'⟩ := log_model_bound_at_finite a δ b
    refine ⟨c + c', ?_⟩
    filter_upwards [hc, hc'] with t h₁ h₂
    rw [abs_le] at h₁ h₂ ⊢
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  · obtain ⟨c, hc⟩ := hi
    obtain ⟨c', hc'⟩ := log_model_bound_at_infinity a δ
    refine ⟨c + c', ?_⟩
    filter_upwards [hc, hc'] with t h₁ h₂
    rw [abs_le] at h₁ h₂ ⊢
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

end ArithmeticCore.MilnorWood2.ChartCover2.FiberLogarithmicEstimates
