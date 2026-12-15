/- Reading edition
Uses integrality of quotients by a nonzero element to transfer valuation domination
between finite sets into uniform multiplicative sup bounds, handling separately the case
where the dominating set is zero.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter
open scoped NNReal Classical

namespace FrameHeightBoundsProof

theorem isIntegral_div_of_dominated (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : IsValuationDominated S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have hBetaPos : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ hBetaPos).mpr (hst.trans ((div_le_one₀ hBetaPos).mp h1))

theorem eq_zero_of_dominated_by_zero {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : IsValuationDominated S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end FrameHeightBoundsProof

open FrameHeightBoundsProof in
theorem domination_of_sup_and_integral : FrameHeightStep := by
  intro hSup hInt hThird K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, ht1Mem, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : ValuedPoint K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => hThird K _ _ (isIntegral_div_of_dominated hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM hRealization using key
    have hProdNeZero : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), hProdNeZero,
      mul_ne_zero hProdNeZero (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have hPhiDiv : ∀ᶠ τ : ValuedPoint K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => gen_eventuallyRingHom.isBetweenAt_of_affine _ _
    have hDivS : ∀ᶠ τ : ValuedPoint K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => gen_eventuallyRingHom.isBetweenAt_of_affine _ _
    filter_upwards [eventually_all.mpr hRealization, hPhiDiv, hDivS, gen_eventuallyRingHom.eventually_map_zero2, (hSup K T T).2]
      with τ hτ hFirstSpec10 hSecondSpec6 h0 hpos
    have hSupTau := (hSup K T T).1 τ
    obtain ⟨a, haMem, ha⟩ := hSupTau.2.2.2.2 ⟨t₁, ht1Mem⟩
    have hTPos10 : 0 < τ.max3 T := hpos.2.mpr ⟨t₁, ht1Mem, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have haMemTZero : a ∈ T₀ := Finset.mem_filter.mpr ⟨haMem, ha0⟩
    have hBound : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.max3 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.max3 T) := by
      intro s
      have hImageLeOne : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := hFirstSpec10 (⟨t, ht⟩, ⟨a, haMemTZero⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (hSupTau.2.2.1 t ht) hTPos10.le
      have hp := hτ (s, ⟨a, haMemTZero⟩) hImageLeOne
      have hq := hSecondSpec6 (s, ⟨a, haMemTZero⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ hTPos10, div_le_iff₀ hTPos10, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, haMemTZero⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have hNonneg : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have hRNonneg : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have hRLe : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.max3 T) := mul_le_mul hRLe hX1 hNonneg hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.max3 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp hTPos10.le)
              (mul_nonneg (Nat.cast_nonneg _) hTPos10.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.max3 T :=
              mul_le_mul hR1 (hX2 hna) hNonneg zero_le_one
          _ = τ.max3 T := one_mul _
    rcases S.eq_empty_or_nonempty with hSEmpty | hNonzero
    · have hS0 : τ.max3 S = 0 := by subst hSEmpty; simp [ValuedPoint.max3]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hSupTau.1, fun _ => hSupTau.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 hNonzero
      rw [he]
      exact hBound ⟨s, hs⟩
  · push Not at hT
    have hS := eq_zero_of_dominated_by_zero hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [gen_eventuallyRingHom.eventually_map_zero2] with τ h0
    have hS0 : τ.max3 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | hNonzero
      · simp [ValuedPoint.max3]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 hNonzero
        rw [he, hS a ha, h0, map_zero]
    have hSupFirst := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using hSupFirst, fun _ => by simpa using hSupFirst⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
