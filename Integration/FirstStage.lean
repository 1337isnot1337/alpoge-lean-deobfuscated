import P.M46214

/-!
# First-stage submodule membership for embedded auxiliary polynomials

Writing the weighted degree as the sum of two coordinate contributions
lets us use the certificate's separate degree bounds. The remaining
condition is divisibility by a factor for each index. When its exponent
vanishes the required factor is one.
-/

open MvPolynomial
open w357961.w560388.w846893
open w439130

namespace RationalAbcReading.Original

open w357961.w560388.w846893 renaming
  v174850 → WittMultiIndex,
  w158898 → constantDepth,
  v957260 → indexWeight,
  w502878 → indicatorWeight,
  w723958 → indexWeight_eq_sum,
  w271546 → weightAtMost,
  w606670 → mem_weightAtMost_iff
open w439130.w564828 renaming
  w167634 → FirstStageImplication,
  w096497 → certificateSpace,
  w392405 → embedTwoVariables,
  w911179 → stageWeight,
  v495401 → stageExponent,
  v485645 → stageFactor

-- Project 11 · P.M10113 · lines 9–74
private theorem weightedDegree_fin_two (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : WittMultiIndex (constantDepth 2 n)) :
    indexWeight p ω x = ω 0 * indexWeight p (indicatorWeight {0}) x + ω 1 * indexWeight p (indicatorWeight {1}) x := by
  simp [indexWeight_eq_sum, Fin.sum_univ_two, indicatorWeight]

-- Each coordinate has weight at most one quarter. The sum of the degrees is at most
-- N.
private theorem weighted_sum_bound {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_le : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (ht₁_le : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 ht₁_le) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 ht₀_le) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht₀_le) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 ht₁_le)
      (sub_nonneg.2 h₁)]

-- Compare the exponent of the required factor with the available vanishing order.
private theorem exponent_le_vanishing_bound {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' he' zero_le_one (by linarith)]

-- Prove the two degree bounds, then check divisibility one index at a time.
theorem first_stage_membership : FirstStageImplication := by
  intro hEmbed hFactor p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, hPvanish⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have hNk : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have hLiftDeg : embedTwoVariables p K r m P ∈ weightAtMost p _ K 1 k :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 ((hEmbed p K r m).1 1 N P hPN) a ha).trans hNk
  have hLiftWeighted : embedTwoVariables p K r m P ∈ weightAtMost p _ K τ (stageWeight D N κ τ 0) := by
    refine (hEmbed p K r m).1 τ _ P (mem_weightAtMost_iff.2 fun a ha => ?_)
    have h1 := mem_weightAtMost_iff.1 hPN a ha
    have h0 := mem_weightAtMost_iff.1 (hPi 0) a ha
    have hdeg1 := mem_weightAtMost_iff.1 (hPi 1) a ha
    rw [weightedDegree_fin_two] at h1 ⊢
    rw [stageWeight]
    exact weighted_sum_bound (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using hdeg1)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hLiftDeg, hLiftWeighted⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  -- The zero exponent requires no vanishing argument.
  simp only [null, sup_bot_eq]
  by_cases h0 : stageExponent r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (embedTwoVariables p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hLiftDeg
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [stageExponent] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have hPve := hPvanish v ((e : ℕ) + 1) (by omega) (by omega)
  have hFactor_ve := hFactor p K r m N (stageExponent r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN hPve
    (by simpa [stageExponent] using exponent_le_vanishing_bound hm he hG)
  simpa [stageFactor] using hFactor_ve

end RationalAbcReading.Original
