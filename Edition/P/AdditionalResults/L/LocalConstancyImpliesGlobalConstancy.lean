/- Reading edition
Combines field-chart realizations, nonvanishing of evaluations and a meromorphic
representation result to show that any function constant near each analytic chart point is
constant on all complex points.
-/

import P.Varieties.D.DirectionsIncludedBundle

set_option autoImplicit false

open Filter Topology

theorem ProjectiveVarieties2.locally_constant_is_constant : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.LocalAnalyticChartExists → ProjectiveVarieties2.chartNonvanishingDensity → ProjectiveVarieties2.weightedAnalyticRationality → ProjectiveVarieties2.chartLocallyConstantIsConstant := by
  classical
  intro _ hMinors2 de hAux E _ _ p m A τ δ₀ δ y hb hr hδ ν hν φ φ'
  obtain ⟨B, c, hBound, hMinors2⟩ := hMinors2 ℂ E p m A τ δ₀ δ y hb hr hδ
  replace de := de ℂ E p m A τ δ₀ δ y hb hr hδ
  obtain ⟨f, g, hfgSpec, h⟩ := hAux E p m A τ δ₀ δ y hb hr hδ (fun _ => 1) (fun ψ => if ν ψ = ν φ' then 1 else 0) 2 0 ⟨φ, one_pos⟩
    (fun ψ R _ _ => ⟨zero_le_one, by split_ifs <;> norm_num⟩) fun U Φ hU w hw => ⟨continuousAt_const,
      fun z => absurd z one_ne_zero, fun _ => ⟨(analyticAt_const (v := if ν (Φ w) = ν φ' then (1 : ℂ) else 0)).congr
        ((hν U Φ hU w hw).mono fun w' e => by simp only [e]), fun _ => ⟨fun _ => 0, 0, analyticAt_const, by simp, by simp⟩⟩⟩
  have hExistsNonvanish : ∀ ψ : A →ₐ[ℂ] ℂ, ∃ ψ' : A →ₐ[ℂ] ℂ, ψ' g ≠ 0 ∧ ν ψ' = ν ψ := fun ψ => by
    have s0 : 0 ≤ ∑ i, ‖ψ (y i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨Φ, h1, h2, -⟩ := hMinors2 ψ (1 + ∑ i, ‖ψ (y i)‖) (le_add_of_nonneg_right s0) fun i =>
      (Finset.single_le_sum (f := fun i => ‖ψ (y i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have mem := Metric.mem_ball_self (x := fun i => ψ (τ i)) (ε := (B * (1 + ∑ i, ‖ψ (y i)‖) ^ c)⁻¹) (by positivity)
    obtain ⟨w, h3, h4⟩ := (((de g hfgSpec).2 _ Φ h1 _ mem).and_eventually (hν _ Φ h1 _ mem)).exists
    exact ⟨Φ w, h3, h4.trans (congrArg ν h2)⟩
  obtain ⟨ψ, a1, a2⟩ := hExistsNonvanish φ
  obtain ⟨ψ', hPsiApprox, hPsiNu⟩ := hExistsNonvanish φ'
  by_contra ne
  have c1 : (0 : ℂ) = ψ f / ψ g := (if_neg fun w => ne (a2.symm.trans w)).symm.trans (h ψ a1).2
  have c2 : (1 : ℂ) = ψ' f / ψ' g := (if_pos hPsiNu).symm.trans (h ψ' hPsiApprox).2
  have hfNe : f ≠ 0 := fun w => by simp [w] at c2
  have f1 : f - g ≠ 0 := fun w => by
    rw [sub_eq_zero.1 w, div_self a1] at c1
    exact zero_ne_one c1
  obtain ⟨χ, hχ⟩ := (de _ (mul_ne_zero (mul_ne_zero hfNe f1) hfgSpec)).1
  rw [map_mul, map_mul, map_sub] at hχ
  have d := right_ne_zero_of_mul hχ
  have hRatio : (if ν χ = ν φ' then (1 : ℂ) else 0) = χ f / χ g := (h χ d).2
  rw [eq_div_iff d] at hRatio
  refine left_ne_zero_of_mul hχ ?_
  rw [← hRatio]
  split_ifs <;> ring
