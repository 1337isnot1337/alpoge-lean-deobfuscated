/- Reading edition
Bounds a combination of logarithmic integrals over a window piece by sums of capped and
deficit weight integrals, using an exponent inequality for the chosen pair.
-/

module

public import P.Zeta.V.ValuationCompatibleWeights

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

theorem integral_bound_of_split_weights {level2 : ℝ≥0} (hModPos3 : 0 < level2) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (hUSubset4 : U ⊆ Set.Ioc b (level2 : ℝ)) (hUSubsetJ : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / level2) = e ∧ 0 < extendedDegree (μ / level2)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (hOneLeE4 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P weight14 : ℝ) (hSizeCeilingEq : 0 ≤ weight14) :
    (level2 : ℝ) * P * (∫ μ in U, 1 / μ) + weight14 * level2 * (∫ μ in U, extendedDegree (μ / level2) / μ) ≤
      (∑ v, ((P + weight14) / 2 * (∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - weight14) / 2 * (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (weight14 * (∫ μ in U, μ / μ)) := by
  classical
  have hLPos : (0 : ℝ) < level2 := by exact_mod_cast hModPos3
  have hUnitANonneg : ∀ v, 0 ≤ complementWeight v := fun v => by fin_cases v <;> norm_num [complementWeight, A]
  have hSumEqTwo : ∑ v, complementWeight v = 2 := by norm_num [complementWeight, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (hUSubset4 hμ).1
  have hUI : U ⊆ Set.Icc b (level2 : ℝ) := fun μ hμ => ⟨(hUSubset4 hμ).1.le, (hUSubset4 hμ).2⟩
  have hIccNeZero : ∀ x ∈ Set.Icc b (level2 : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (level2 : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [cappedLinearWeight, Set.indicator_of_mem (hUSubsetJ hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (hUnitANonneg v), Real.coe_toNNReal _ hk]
  have hRatioEqOn : ∀ v, Set.EqOn (fun μ => (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [linearDeficitWeight, Set.indicator_of_mem (hUSubsetJ hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (hUnitANonneg v), Real.coe_toNNReal _ hk]
  have hScaledRatioEqOn : Set.EqOn (fun μ => extendedDegree (μ / level2) / μ)
      (fun μ => (μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ|) / level2 / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (level2 : ℝ) * (μ / level2) = μ := by field_simp
    have hx : μ / level2 - ∑ v, |complementWeight v - (e v : ℝ) * (μ / level2)| = (μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ|) / level2 := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (level2 : ℝ) * complementWeight v - (e v : ℝ) * μ = level2 * (complementWeight v - (e v : ℝ) * (μ / level2)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos hLPos, eq_div_iff hLPos.ne']
      ring
    have ht : 0 < μ / level2 - ∑ v, |complementWeight v - (e v : ℝ) * (μ / level2)| := by
      unfold extendedDegree at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show extendedDegree (μ / level2) / μ = (μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ|) / level2 / 2 / μ
    unfold extendedDegree
    rw [h1, max_eq_right ht.le, hx]
  have hOverlapLower : ∀ μ ∈ U, μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ| ≤
        min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((level2 : ℝ) * complementWeight v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((level2 : ℝ) * complementWeight v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hOneLeE4 v) hμ0.le
      rcases le_total ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = level2 * complementWeight v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (hRatioEqOn v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) + max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 = level2 * complementWeight v := by
        rcases le_total ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) / μ + max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 / μ = level2 * complementWeight v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact hIccNeZero))
    · exact hint _ (by fun_prop (disch := exact hIccNeZero))
  have hSumIntegralsEq : ∑ v, ((∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * level2 * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, hSumEqTwo]
    ring
  have hIntegralSubEq : ∀ v, (∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) / μ - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (hRatioEqOn v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact hIccNeZero))) (hint _ (by fun_prop (disch := exact hIccNeZero)))).symm
  have hR : ∑ v, ((∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => hIntegralSubEq v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) / μ - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((level2 : ℝ) * complementWeight v) ((e' v : ℝ) * μ) - max ((level2 : ℝ) * complementWeight v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact hIccNeZero))
  have hB : 2 * (level2 : ℝ) * (∫ μ in U, extendedDegree (μ / level2) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU hScaledRatioEqOn, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact hIccNeZero))) (hint _ (by fun_prop (disch := exact hIccNeZero))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have hMuNeZero : μ ≠ 0 := hμ0.ne'
      have hLNeZero : (level2 : ℝ) ≠ 0 := hLPos.ne'
      have heq : 2 * (level2 : ℝ) * ((μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ|) / level2 / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(level2 : ℝ) * complementWeight v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (hOverlapLower μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact hIccNeZero))
    · exact hint _ (by fun_prop (disch := exact hIccNeZero))
  have alg : ∀ (total3 auxFirst auxSecond : ℝ) (firstVec secondVec : Fin 3 → ℝ), ∑ v, (firstVec v + secondVec v) = 2 * level2 * total3 →
      2 * (level2 : ℝ) * auxSecond + 2 * (δ : ℝ) * auxFirst ≤ ∑ v, (firstVec v - secondVec v) →
      (level2 : ℝ) * P * total3 + weight14 * level2 * auxSecond ≤
        (∑ v, ((P + weight14) / 2 * firstVec v + (P - weight14) / 2 * secondVec v)) - δ * (weight14 * auxFirst) := by
    intro total3 auxFirst auxSecond firstVec secondVec h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 hSizeCeilingEq
    have h4 : P * ∑ v, (firstVec v + secondVec v) = P * (2 * level2 * total3) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ hSumIntegralsEq hB


end ZetaTheory.Filter.ValuationCompatibleWeights
