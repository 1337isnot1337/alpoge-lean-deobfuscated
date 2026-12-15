/- Reading edition
P.M78620 · Without zeros nearby, f at most doubles

Let f be Taylor-dominated at t with data (μ, κ, ρ), let 0 < s ≤ θρ with θ as in P.M26999, and
suppose f has no zero in |z − t| < s. Then |f(z)| ≤ 2|f(t)| for |z − t| < σs, where
σ = (4(μ + 1))^(−3(μ + 1)²)/2 (`sig`, source lines 25–162).

Choice of radius. Put L = 4(μ + 1). Start from the radius σs and multiply repeatedly by L³. By
P.M88524, after i ≤ (μ + 1)² steps there is a radius r at which one Taylor term
X = |a_k|rᵏ is at least L times each other term of degree up to μ (lines 40–51). The value of σ
is chosen so that σL^(3(μ + 1)²) = 1/2, which gives σs ≤ r ≤ s/2 (lines 14–17 and 52–60).

Size of the error. For |y − t| ≤ r the other μ terms add up to at most μX/L ≤ X/4. By P.M54433
the remainder is at most 2κ(r/ρ)X ≤ X/16, because r ≤ θρ/2 and κθ ≤ 1/16. So
|f(y) − a_k(y − t)ᵏ| ≤ 3X/8 (lines 79–118).

If k = 0, then X = |f(t)| and |f(z)| ≤ (11/8)|f(t)| (lines 121–130). The case k ≥ 1 cannot
occur. There the constant term gives |f(t)| ≤ X/L ≤ X/4, while |f| ≥ 5X/8 on the circle
|y − t| = r. Since f has no zero, 1/f is holomorphic, and the maximum principle for 1/f gives
|f(t)| ≥ 5X/8 (lines 131–162).

P.M67952 uses the bound on discs around points that stay away from the zeros.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.C.CauchyTaylorFoundations
import P.AdditionalResults.E.ExponentialSumGrowthShifts
import P.AdditionalResults.D.DominatedZeroCounting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace ModularUnlikelyIntersections.A.ZeroCounting

theorem sig_mul_pow_eq_half (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end ModularUnlikelyIntersections.A.ZeroCounting

namespace ModularUnlikelyIntersections.A

open ModularUnlikelyIntersections.A.ZeroCounting

theorem doubling_of_remainder_growth (hRemainder : DominatedTaylorRemainder) (h2b : SimultaneousGrowth) : ZeroFreeDoubling := by
  intro μ κ ρ f t s hρ hDom hs hsLe hnz z hz
  have hDomData := hDom
  obtain ⟨hκ, hdiff, l0, hl0, hl0Ne, -⟩ := hDomData
  set θ := doubleLowerThreshold μ κ with hThetaDef
  have hθ : 0 < θ := doubleLowerThreshold_pos μ κ hκ
  have hThetaMulEqOne : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := doubleLowerThreshold_mul μ κ hκ
  have hKappaBound := sixteen_le_threshold_denom μ κ hκ
  have hThetaLe : θ ≤ 1 / 16 := by nlinarith
  have hOneLeEightPow : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have hKappaTheta : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have hFourLeL : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have hOneLtL : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, hMaxIndex⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖taylorCoeff (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) hOneLtL (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have hExpEq : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := hMaxIndex ()
  have hExpEqPow : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, hExpEq]
  have hOneLePow : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ hOneLtL.le
  have hsPrimePos : 0 < s' := by positivity
  have hSigLe : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have hsPrimeLeHalf : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ hOneLtL.le (by omega)
    have h2 := sig_mul_pow_eq_half μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [hExpEqPow] at hk
  set X := ‖taylorCoeff (k : ℕ) f t‖ * s' ^ (k : ℕ) with hXDef17
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖taylorCoeff (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have hTermLe : ∀ l : Fin (μ + 1), ‖taylorCoeff (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖taylorCoeff (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have hXPos : 0 < X := by
    have h := hTermLe ⟨l0, by omega⟩
    have : 0 < ‖taylorCoeff l0 f t‖ * s' ^ l0 := mul_pos (norm_pos_iff.mpr hl0Ne) (pow_pos hsPrimePos _)
    simp only at h
    linarith
  have hDominant : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - taylorCoeff (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have hDistLe : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := hRemainder μ κ ρ f t hρ hDom y hDistLe
    have hsplit : f y - taylorCoeff (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), taylorCoeff j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, taylorCoeff (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => taylorCoeff j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, taylorCoeff (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have hOtherTerms : ∀ j ∈ Finset.univ.erase k, ‖taylorCoeff (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have hPowNormLe : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖taylorCoeff (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖taylorCoeff (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left hPowNormLe (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum hOtherTerms).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have hTailBound : 2 * κ * (‖y - t‖ / ρ) * (‖taylorCoeff l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖taylorCoeff l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := hTermLe ⟨l, by omega⟩
        simp only at h
        have : ‖taylorCoeff l f t‖ * ‖y - t‖ ^ l ≤ ‖taylorCoeff l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : taylorCoeff 0 f t = f t := by simp [taylorCoeff]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hkReal | hkReal
  ·
    have hX : X = ‖f t‖ := by rw [hXDef17, hkReal, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := hDominant z hzt
    rw [hkReal, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have hftNe : f t ≠ 0 := hnz t (mem_ball_self hs)
    have hZeroNeK : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at hkReal
      simp at hkReal
    have hZeroTerm := hlt ⟨0, by omega⟩ hZeroNeK
    simp only [pow_zero, mul_one, hft] at hZeroTerm
    have hftLe : ‖f t‖ ≤ X / 4 := by
      refine hZeroTerm.trans ?_
      exact div_le_div_of_nonneg_left hXPos.le (by norm_num) hFourLeL
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have hInvDiff : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (hInvDiff.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ hsPrimePos.ne']; exact mem_closedBall_self hsPrimePos.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr hftNe) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ hsPrimePos.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := hDominant y hy.le
      have hak : ‖taylorCoeff (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (taylorCoeff (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem zero_free_doubling : ZeroFreeDoubling := doubling_of_remainder_growth dominated_remainder_estimate simultaneousGrowth

end ModularUnlikelyIntersections.A
