/- Reading edition
Proves that convergent Laurent series on the punctured disk are integrally closed in their
fraction ratios, using root bounds for monic polynomials and boundedness of quotients near
zero.
-/

import P.GeometricBounds.A.AbsolutelyConvergentLaurentEvaluation
import P.GeometricBounds.L.LaurentDifferentiationAndLeadingLimits
import P.GeometricBounds.R.RemovableSingularitiesOnComplexDisks
import P.GeometricBounds.H.HolomorphicDiscLaurentExpansion
import P.GeometricBounds.A.AnalyticityOfConvergentEvaluation

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.IntegralClosure3

open ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound LaurentEvaluation
open ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.WittPerturbations
open ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.Analyticity

private lemma norm_root_le_one_add_sum_norm4 {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma single_mem_convergent (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ convergentLaurentAlgebra := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma eval_single_mul {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : evalAt4 (HahnSeries.single n 1 * y) s = s ^ n * evalAt4 y s := by
  have h := map_mul (chartEvalAlgHom3 s hs hs1) ⟨_, single_mem_convergent n 1⟩ ⟨y, hy⟩
  simp only [laurent_eval_hom_apply] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, single_mem_convergent n 1⟩ * ⟨y, hy⟩ : convergentLaurentAlgebra) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold evalAt4
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma bounded_quotient_near_zero {y c : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) (hc : c ∈ convergentLaurentAlgebra) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖evalAt4 y t / evalAt4 c t‖ ≤ C := by
  set k := c.order
  have hY := LaurentDifferentiation.tendsto_rescaled_laurent_sum hy k hyc
  have hC := LaurentDifferentiation.tendsto_rescaled_laurent_sum hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hCoeffNe : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC hCoeffNe).norm
  have hEventuallyLt : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖evalAt4 y t / evalAt4 c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht htNe16
    have htNe : t ≠ 0 := htNe16
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ htNe
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEventuallyLt)
  exact ⟨ε, hε, _, fun t ht htNe16 => (hball (by simpa using ht) htNe16).le⟩

theorem mem_convergent_of_integral {f : ℂ⸨X⸩} (hf : IsIntegral convergentLaurentAlgebra f) {c : ℂ⸨X⸩}
    (hc : c ∈ convergentLaurentAlgebra) (hc0 : c ≠ 0) (hcf : c * f ∈ convergentLaurentAlgebra) : f ∈ convergentLaurentAlgebra := by
  classical
  by_cases hfZero15 : f = 0
  · rw [hfZero15]
    exact Subalgebra.zero_mem _
  obtain ⟨p, hpSpec, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ convergentLaurentAlgebra := Subalgebra.mul_mem _ (single_mem_convergent _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 hfZero15),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 hfZero15]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖evalAt4 (p.coeff i : ℂ⸨X⸩) t‖
  have hGNonneg : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖evalAt4 y t / evalAt4 c t‖ ≤ G t := by
    intro t htNe16 htMem18
    have hEvalY : evalAt4 y t = t ^ (N : ℤ) * evalAt4 (c * f) t := eval_single_mul hcf N htNe16 htMem18
    by_cases hct : evalAt4 c t = 0
    · rw [hct, div_zero, norm_zero]
      exact hGNonneg t
    set φ := evalAt4 (c * f) t / evalAt4 c t with hPhiEq4
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : convergentLaurentAlgebra) ^ (d - i) * (⟨c * f, hcf⟩ : convergentLaurentAlgebra) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiLe4 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c hiLe4]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (chartEvalAlgHom3 t htNe16 htMem18) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, laurent_eval_hom_apply] at hE
    have hEvalOne : evalAt4 (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (chartEvalAlgHom3 t htNe16 htMem18)
      simpa [laurent_eval_hom_apply] using this
    have hlead : p.coeff d = 1 := hpSpec.coeff_natDegree
    have hRootEq : φ ^ d + ∑ i ∈ Finset.range d, evalAt4 (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : evalAt4 c t ^ d *
          (∑ i ∈ Finset.range (d + 1), evalAt4 (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiLe4 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hPhiEq4, div_pow, ← pow_sub_mul_pow (evalAt4 c t) hiLe4]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, hEvalOne, one_mul] at hsum
      linear_combination hsum
    have hφ := norm_root_le_one_add_sum_norm4 hRootEq
    rw [hEvalY, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) htMem18.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, hEpsSpec⟩ := eval_ne_zero_near_zero hc hc0
  have hiso := DiskSingularities.isolated_zeros_of_nonvanishing_near_zero one_pos (eval_differentiableOn hc)
    ⟨ε₀, hε₀, hEpsSpec⟩
  set S : Set ℂ := {t | t = 0 ∨ evalAt4 c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht hDistLt9 => ?_⟩
      rintro (h0 | h0)
      · exact hDistLt9 (h0.trans hs0.symm)
      · exact h t ht hDistLt9 h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht hDistLt9 => ?_⟩
      have htMem18 : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have hDistLtNorm2 : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at hDistLtNorm2
        exact lt_irrefl _ hDistLtNorm2
      · exact h t htMem18 hDistLt9 h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => evalAt4 y t / evalAt4 c t) (ball 0 1 \ S) :=
    ((eval_differentiableOn hy).mono hsub).div ((eval_differentiableOn hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖evalAt4 y t / evalAt4 c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact bounded_quotient_near_zero hy hc hc0 hyc
    have hsMem : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have hGCont : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((eval_differentiableOn (p.coeff i).2).differentiableAt
        (hopen.mem_nhds hsMem)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (hGCont.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have hDistLtDelta : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have hDistLt9 : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have hDistLtNorm : dist t s < ‖s‖ := lt_of_lt_of_le hDistLt9 (min_le_left _ _)
    have special_image_bound_assembly : dist t s < 1 - ‖s‖ := lt_of_lt_of_le hDistLt9 (min_le_right _ _)
    have htNe16 : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at hDistLtNorm
      exact lt_irrefl _ hDistLtNorm
    have htMem18 : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at special_image_bound_assembly
      linarith [norm_sub_rev t s]
    exact (hbound t htNe16 htMem18).trans (hGδ hDistLtDelta).le
  obtain ⟨g, hg, hgEq⟩ := DiskSingularities.exists_holomorphic_extension2 hS hψ hb
  obtain ⟨P, hP, -, hPEq⟩ := exists_laurent_series_of_holomorphic hg
  have hD : c * P - y = 0 := by
    refine eq_zero_of_eval_vanish_near_zero (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t htNe16 ht => ?_
    have htLtEps : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have htMem18 : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := hEpsSpec t htNe16 htLtEps
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr htMem18, by
      rintro (h | h)
      exacts [htNe16 h, hct h]⟩
    have hE := map_sub (chartEvalAlgHom3 t htNe16 htMem18) ((⟨c, hc⟩ : convergentLaurentAlgebra) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [laurent_eval_hom_apply] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : convergentLaurentAlgebra) * ⟨P, hP⟩ - ⟨y, hy⟩ : convergentLaurentAlgebra) : ℂ⸨X⸩) from rfl,
      hE, hPEq t htNe16 htMem18, hgEq t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (single_mem_convergent _ _) hP

end ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.IntegralClosure3
