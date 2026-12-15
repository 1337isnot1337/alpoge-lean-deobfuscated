/- Reading edition
Sums local determinant inequalities weighted by logarithmic prime norms to bound a
nonnegative weighted sum using vanishing orders of ρ and denominator contributions from
two j-values.
-/

module
public import P.Consequences.F.FinitePlaceLogsAndVanishingOrdersPart2
public import P.Consequences.F.FiniteProjectiveVanishingSupportPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem sum_log_norm_le_of_local_bounds {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hN : 0 < N)
    (hg : ∀ w, 0 ≤ g w) (hLocalBound40 : ∀ w, WeightedJOrderBound p A N ρ j₁ j₂ w (g w)) :
    (N : ℝ) * ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ᶠ w, (projectiveVanishingOrder w ρ : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (A / p : ℝ) * (∑ᶠ w, max 0 (-(projectiveVanishingOrder w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) +
          ∑ᶠ w, max 0 (-(projectiveVanishingOrder w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ)) := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 L)) :=
    ((finite_projective_vanishing_support ρ).union ((finite_projective_vanishing_support j₁).union
      (finite_projective_vanishing_support j₂))).toFinset with hS
  have hoff : ∀ w, w ∉ S → projectiveVanishingOrder w ρ = 0 ∧ projectiveVanishingOrder w j₁ = 0 ∧ projectiveVanishingOrder w j₂ = 0 := by
    intro w hw
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_not] at hw
    exact hw
  have hg0 : ∀ w, w ∉ S → g w = 0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hoff w hw
    have h := hLocalBound40 w
    simp only [WeightedJOrderBound, weightedNegativeJOrders, h1, h2, h3, Int.cast_zero, min_self, add_zero,
      mul_zero, zero_add] at h
    have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
    have : g w ≤ 0 := by nlinarith [hg w]
    exact le_antisymm this (hg w)
  have hsupp : ∀ f : HeightOneSpectrum (𝓞 L) → ℝ, (∀ w, w ∉ S → f w = 0) →
      Function.support f ⊆ (S : Set _) := by
    intro f hf w hw
    by_contra h
    exact hw (hf w h)
  rw [finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [hg0 w hw]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.2]),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hl := (log_abs_norm_pos2 w).le
  have h := hLocalBound40 w
  simp only [WeightedJOrderBound, weightedNegativeJOrders] at h
  have hm : ∀ a : ℝ, min 0 a = -max 0 (-a) := fun a => by
    rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_left (neg_nonpos.mpr ha), neg_zero]
    · rw [min_eq_right ha, max_eq_right (neg_nonneg.mpr ha), neg_neg]
  rw [hm, hm] at h
  have hc : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hl]

end ArithmeticResults
