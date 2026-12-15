/- Reading edition
Uses generic trace divisibility and integral closedness to obtain uniform power bounds for
scaled differential coefficients near every finite complex parameter.
-/

import P.GeometricBounds.T.TraceLimitsAndFiberRadicals
import P.GeometricBounds.D.DedekindRadicalDivisibilityCriterion

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open LaurentBasics

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

private theorem trace_tendsto_zero_of_factor_relation (hb : IsPolyBasis φ b) {β : ℂ} {m : ℕ} {E : ℂ[X]}
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ periodPoints2 φ T, x y * x a = ((X - C β) ^ m * E).eval T * Q.eval T) {s y : A}
    (hs : s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a)) (z : A) :
    Tendsto (fun T => ∑ᶠ x ∈ periodPoints2 φ T, x z * x s) (𝓝[≠] β) (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := h (z * y)
  have hl : Tendsto (fun T => ((X - C β) * E * Q).eval T) (𝓝[≠] β) (𝓝 0) :=
    (((X - C β) * E * Q).continuous.tendsto' β 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine hl.congr' ?_
  filter_upwards [hQ.filter_mono (nhdsNE_le_cofinite β), self_mem_nhdsWithin] with T hT hNonzero
  rw [finsum_mem_eq_finite_toFinset_sum _ (hb.periodPoints_finite T)] at hT ⊢
  refine mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.2 hNonzero)) ?_
  have e : ∀ x ∈ (hb.periodPoints_finite T).toFinset, (T - β) ^ m * (x z * x s) = (T - β) * (x (z * y) * x a) := fun x hx => by
    have e := congrArg x hs
    simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      show x φ = T from (hb.periodPoints_finite T).mem_toFinset.1 hx] at e ⊢
    linear_combination x z * e
  rw [Finset.mul_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, hT]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring

theorem local_growth_of_trace_divisibility (hb : IsPolyBasis φ b) (hk : 0 < k) (hCardEventually2 : ∀ᶠ T in cofinite, (periodPoints2 φ T).ncard = k)
    (hA : IsIntegrallyClosed A) (hD : D ≠ 0)
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ periodPoints2 φ T, x y * x a = D.eval T * Q.eval T) (β : ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in 𝓝[≠] β, ∀ x ∈ periodPoints2 φ T, ‖(T - β) * (x a / D.eval T)‖ ^ N ≤ C * ‖T - β‖ := by
  have := hb.isDedekindDomain_of_integrallyClosed hA
  obtain ⟨E, hE, hβ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD β
  generalize D.rootMultiplicity β = m at hE
  subst hE
  have ht : φ - algebraMap ℂ A β ≠ 0 := fun e => X_sub_C_ne_zero β (hb.aeval_injective (by simpa using e))
  have hMulEqImp : ∀ s y : A, s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a) →
      s ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := fun s y hs => mem_fiber_radical_of_vanishing hb
    (fiber_vanishes_of_trace_tendsto_zero hb hk hCardEventually2 (trace_tendsto_zero_of_factor_relation hb h hs))
  obtain ⟨s, hs⟩ := pow_dvd_of_multipliers_mem_radical ht hMulEqImp
  obtain ⟨n, hn⟩ := hMulEqImp s 1 (by rw [one_mul, hs, mul_comm])
  obtain ⟨z, hz⟩ := (Ideal.mem_span_singleton.1 hn).mul_right s
  obtain ⟨M, N, hM, hz'⟩ := hb.card_weightLevel_sqrt_growth z
  have hE : E.eval β ≠ 0 := fun e => hβ (dvd_iff_isRoot.2 e)
  have hc : ContinuousAt (fun T : ℂ => M * (1 + ‖T‖ ^ 2) ^ N / ‖E.eval T‖ ^ (n + 1)) β :=
    ContinuousAt.div (by fun_prop) (E.continuous.norm.pow _).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.2 hE))
  refine ⟨n + 1, M * (1 + ‖β‖ ^ 2) ^ N / ‖E.eval β‖ ^ (n + 1) + 1, n.succ_pos, ?_⟩
  filter_upwards [(hc.eventually (eventually_le_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with T hT hNonzero
  rintro x rfl
  have e₁ := congrArg x hs
  have e₂ := congrArg x hz
  simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at e₁ e₂
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← mul_div_assoc, e₁,
    mul_div_mul_left _ _ (pow_ne_zero m (sub_ne_zero.2 hNonzero)), norm_div, div_pow, ← norm_pow, pow_succ (x s), e₂,
    norm_mul, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hz' x) (by positivity)).trans hT) (norm_nonneg _)

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
