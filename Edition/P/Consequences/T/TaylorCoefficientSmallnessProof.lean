/- Reading edition
Combines strip interpolation, bilinear bounds, factorization, Cauchy estimates and
parameter inequalities to show all low Taylor coefficients of the auxiliary function are
below exp(−l²T/10).
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open Real

namespace TaylorSmallnessAssembly

private lemma first_period_ne_zero5 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma gridSize_odd (l : ℝ) (T : ℕ) : Odd (gridSize l T) := by
  unfold gridSize
  exact odd_two_mul_add_one _

private lemma scaled_cauchyRadius_le (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * cauchyRadius p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero5 Λ)
  have hPPos : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have hSuccALeSuccT : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold cauchyRadius
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact hSuccALeSuccT
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end TaylorSmallnessAssembly

open TaylorSmallnessAssembly in
theorem taylor_smallness_assembly : TaylorSmallnessAssembly := by
  intro hExpansion hBoundsOf hApprox hGroupEstimate hSumMul p _ Λ N T l S S' G G' c hp3 hodd hl hReductionBound hω hLabelBound hT hTPow hN hG hG' hc hcb hThreeCases a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero5 Λ)
  obtain ⟨hrn, hExpNegSqLeInv, hSumMulBound⟩ := hSumMul p N T l ‖Λ.ω₁‖ hp3 hl hw hω hLabelBound hT hTPow hN
  have hOneLeL : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ hOneLeL
  have hOneLeT : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hOneLeL) hT
    exact_mod_cast this
  have hInvEightLLeQuarter : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hExpNegSqLeQuarter : Real.exp (-l ^ 2) ≤ 1 / 4 := hExpNegSqLeInv.trans hInvEightLLeQuarter
  have hExpNegSqLeHalf : Real.exp (-l ^ 2) ≤ 1 / 2 := hExpNegSqLeQuarter.trans (by norm_num)
  have hn₁ : 1 ≤ gridSize l T := by unfold gridSize; omega
  have hbounds := hBoundsOf p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, hRemainingBound⟩ := hbounds
  have hBilinearExpansion := hExpansion (bilinearCombination G G' c) (l ^ 7) (stripSupBound p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (gridSize l T) (2 * T)
    (gridSize_odd l T) hY (by omega) (Real.exp_pos _) hExpNegSqLeHalf hA1 hA2
    (fun t s ht hs => ⟨(hRemainingBound t s ht hs).1, by
      refine (hRemainingBound t s ht hs).2.trans ?_
      unfold stripSupBound; linarith⟩)
    (fun i hi j hj => by simpa using hThreeCases i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < cauchyRadius p T l := by unfold cauchyRadius; positivity
  have hGroupBound := hGroupEstimate p Λ c S S' (bilinearCombination G G' c) a k (gridSize l T) (Real.exp (-l ^ 2))
    (cauchyRadius p T l) (interpolationError2 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd hReductionBound hn₁ hR hσ hrn hExpNegSqLeQuarter (scaled_cauchyRadius_le Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans hExpNegSqLeInv), hG'.2.1 t (ht.trans hExpNegSqLeInv)⟩)
    (fun t s ht hs => by simpa [interpolationError2] using hBilinearExpansion t s ht hs)
    (fun t s ht hSBound => hApprox p Λ l (l ^ 7) S S' G G' c t s hodd hReductionBound (by positivity) hG hG' ht hSBound)
  exact hGroupBound.trans_lt (hSumMulBound k hk)

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
