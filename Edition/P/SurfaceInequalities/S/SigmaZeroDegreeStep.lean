/- Reading edition
Combines many arithmetic and structural inputs to prove a degree statement for padded
section tuples under a vanishing condition at a distinguished element and a degree
hypothesis.
-/

import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem sigma_zero_step : VolumeAxiomsStep := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs hSigmaAux hd
  have hC := k.saturated_of_lift_base
  have h := k.hMoment3 ht
  obtain ⟨Z, hZAux, hZSpec⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, hRAux⟩ := hR L Ω F t ht ι s hs0 Z hZAux
  have hσ := (hZSpec l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize constLinearCombination Ω s l = σ at hσ hRAux h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs hSigmaAux).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (sectionDivisor Ω s σ).support, sectionDivisor Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := hRAux y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (sectionDivisor Ω s σ).support, Finsupp.single y 1 = sectionDivisor Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : NormalizedPlace L t, sectionGauge s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := mean_section_gauge_eq_coeff_degree k hN ht hs0 hσ.1 hσ.2.1
  have hWitness := (HasMeanValue.map_zero10 h).le h hm fun b => neg_log_one ▸ neg_log_le_of_le (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s (n + 1) b.1) (riemannRochSpace2 Ω ((n + 1) • poleDivisor Ω s)) ≤
      avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) + (n + 1) * intersectionValue L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (sectionDivisor Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ riemannRochSpace2 Ω ((n + 1) • poleDivisor Ω s - sectionDivisor Ω s σ) ↔ φ ∈ riemannRochSpace2 Ω (n • poleDivisor Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.spaceMono, hC.spaceMono]
      refine forall_congr' fun x => ?_
      rw [x.upperTail_iff_of_ne_zero hφ, x.upperTail_iff_of_ne_zero (mul_ne_zero hσ.1 hφ), hC.existence3 Ω F x _ _ hσ.1 hφ, succ_nsmul, sectionDivisor,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hσ.1]
      omega
    have hW : (riemannRochSpace2 Ω ((n + 1) • poleDivisor Ω s - sectionDivisor Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = riemannRochSpace2 Ω (n • poleDivisor Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, hWitness, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using hWitness)
    have hD := k.degreeSub.degree L Ω t ht F F F
    have hDimSub := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (riemann_roch_space_mono hC.spaceMono (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : NormalizedPlace L t => sectionGauge s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (sectionGauge s 1 b.1 σ)⁻¹) hDimSub (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [neg_log_inv] using (hm.neg2 h).1) fun b v hWitness => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem hWitness)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.heights2 L Ω t ht F _ _ 0 hDimSub).1] at a2
    simp only [neg_log_inv, (hm.neg2 h).2] at a2
    have a3 := hC.weightPos Ω F (n • poleDivisor Ω s) (by rw [← natCast_zsmul, Divisor2.degree_zsmul]; positivity)
    rw [← natCast_zsmul (poleDivisor Ω s) n, Divisor2.degree_zsmul, natCast_zsmul] at a3
    have hFinrankLe : (finrank Ω (riemannRochSpace2 Ω (n • poleDivisor Ω s)) : ℝ) ≤ (n + 1) * (poleDivisor Ω s).indexWeight := by
      have : (finrank Ω (riemannRochSpace2 Ω (n • poleDivisor Ω s)) : ℤ) ≤ (n + 1) * (poleDivisor Ω s).indexWeight := by linarith
      exact_mod_cast this
    have hMulLe := mul_le_mul_of_nonneg_right hFinrankLe hWitness
    rw [intersectionValue, Finsupp.sum, Finset.sum_congr rfl (g := fun y => negativeFirstMoment L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize intersectionValue L t s s σ = r at step
  have key : ∀ n : ℕ, avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ≤
      avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s 0 b.1) (riemannRochSpace2 Ω ((0 : ℕ) • poleDivisor Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s 0 b.1) (riemannRochSpace2 Ω ((0 : ℕ) • poleDivisor Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
