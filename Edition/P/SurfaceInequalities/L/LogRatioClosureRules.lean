/- Reading edition
Proves log-ratio definable functions are closed under congruence, logarithms of ratios,
negation, integer multiples, maximum, minimum and finite infima, using logarithm
compatibility with max, min and infima of positive reals.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter

namespace LogRatioRulesProof

variable {K : Type} [Field K] {A : Subfield K}

theorem log_ratio_congr_eventually {f g : ValuedPoint K → ℝ} (hf : IsLogRatioDefinable A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : IsLogRatioDefinable A g := by
  obtain ⟨S, T, hSA, hSubset61, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, hSubset61, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem log_ratio_zero : IsLogRatioDefinable A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem log_ratio_of_sup_ratio (hS : supSizeStatement) {f : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) : IsLogRatioDefinable A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, hSubset61, ⟨t, ht, hNonzero53⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, hSubset61, hs, ⟨t, ht, hNonzero53⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, hNonzero53⟩).ne']
  · refine log_ratio_congr_eventually log_ratio_zero ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.max3 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem logRatio_exists_ratio (hS : supSizeStatement) {f : ValuedPoint K → ℝ} (hf : IsLogRatioDefinable A f) :
    ∃ g, IsRatioOfValuationSuprema A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, hSubset61, ⟨s, hs, hs0⟩, ⟨t, ht, hNonzero53⟩, hf⟩ := hf
  refine ⟨fun τ => τ.max3 S / τ.max3 T, ⟨S, T, hSA, hSubset61, ⟨t, ht, hNonzero53⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.max3 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.max3 T := h2.2.mpr ⟨t, ht, hNonzero53⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem logRatio_of_eq_log (hS : supSizeStatement) {f g : ValuedPoint K → ℝ} (hg : IsRatioOfValuationSuprema A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : IsLogRatioDefinable A f :=
  log_ratio_congr_eventually (log_ratio_of_sup_ratio hS hg) (h.mono fun _ h => h.symm)

theorem log_max_of_pos2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_iInf {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem logRatio_nat_mul (hS : supSizeStatement) (hM : RatioRules A) {f : ValuedPoint K → ℝ} (hf : IsLogRatioDefinable A f) (n : ℕ) :
    IsLogRatioDefinable A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := logRatio_exists_ratio hS hf
  refine logRatio_of_eq_log hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end LogRatioRulesProof

open LogRatioRulesProof in
theorem log_ratio_rules_statement_holds : logRatioRulesStatement := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, IsLogRatioDefinable A f → IsLogRatioDefinable A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := logRatio_exists_ratio hS hf
    refine logRatio_of_eq_log hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => log_ratio_congr_eventually hf hfg, fun f hf => log_ratio_of_sup_ratio hS hf, log_ratio_zero, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := logRatio_exists_ratio hS hf
    obtain ⟨g', hg', hLocalBound17⟩ := logRatio_exists_ratio hS hf'
    refine logRatio_of_eq_log hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, hLocalBound17] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact log_ratio_congr_eventually (logRatio_nat_mul hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact log_ratio_congr_eventually (neg _ (logRatio_nat_mul hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := logRatio_exists_ratio hS hf
    obtain ⟨g', hg', hLocalBound17⟩ := logRatio_exists_ratio hS hf'
    refine logRatio_of_eq_log hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, hLocalBound17] with τ h h'
    rw [h.2, h'.2, log_max_of_pos2 h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := logRatio_exists_ratio hS hf
    obtain ⟨g', hg', hLocalBound17⟩ := logRatio_exists_ratio hS hf'
    refine logRatio_of_eq_log hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, hLocalBound17] with τ h h'
    rw [h.2, h'.2, log_min h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => logRatio_exists_ratio hS (hf i)
    refine logRatio_of_eq_log hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [log_iInf fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
