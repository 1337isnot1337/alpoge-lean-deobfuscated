/- Reading edition
Dominates Gaussian terms by two-sided geometric series and sums product series. Bounds
theta values by exp(−μ)(8K+8)^g under a quadratic lower bound, so theta null vectors are
bounded by (8K+8)^g.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.T.ThetaNullConeDefinitions
import P.AdditionalResults.T.ThetaSeriesBasicIdentities

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem hasSum_fin_product_real {α : Type} {l : ℕ} {a : Fin l → α → ℝ} {s : Fin l → ℝ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    have e : ((fun f : Fin (l + 1) → α => ∏ j, a j (f j)) ∘ Fin.consEquiv fun _ => α) =
        fun p => a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j) := funext fun p => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact this

theorem hasSum_geometric_two_sided (K : ℕ) (c : ℤ) :
    HasSum (fun k : ℤ => 3 * ((K : ℝ) / (K + 1)) ^ (k + c).natAbs) (3 * (2 * K + 1)) := by
  have k₀ : (0 : ℝ) < K + 1 := by positivity
  have a := hasSum_geometric_of_lt_one (r := (K : ℝ) / (K + 1)) (by positivity) (by rw [div_lt_one k₀]; linarith)
  have b : HasSum (fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      ((1 - (K : ℝ) / (K + 1))⁻¹ + (1 - (K : ℝ) / (K + 1))⁻¹ * (K / (K + 1))) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      (by simpa only [Int.natAbs_natCast] using a) (by
      have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [e, pow_succ] using a.mul_right ((K : ℝ) / (K + 1)))
  refine HasSum.mul_left _ ?_
  have e : (1 - (K : ℝ) / (K + 1))⁻¹ = K + 1 := by
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ k₀.ne', show (K : ℝ) + 1 + K = 2 * K + 1 by ring] at b
  have := (Equiv.addRight c).hasSum_iff.2 b
  simpa only [Function.comp_def, Equiv.coe_addRight] using this

theorem gaussian_le_geometric {K : ℕ} (z : K ≠ 0) (k : ℤ) (a : ℝ) :
    Real.exp (-((k + a) * (k + a) / K)) ≤ 3 * ((K : ℝ) / (K + 1)) ^ (k + round a).natAbs := by
  have k₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have k₀ : (0 : ℝ) < K := by linarith
  have b : Real.exp (-(1 / K)) ≤ (K : ℝ) / (K + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have c : (((k + round a).natAbs : ℕ) : ℝ) - 1 ≤ (k + a) * (k + a) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, ← abs_mul_abs_self (k + a)]
    have u := abs_sub_round a
    have v := abs_sub (k + a) (a - round a)
    rw [show k + a - (a - round a) = (k : ℝ) + round a by ring] at v
    nlinarith [sq_nonneg (|k + a| - 1 / 2)]
  generalize (k + round a).natAbs = N at c ⊢
  calc _ ≤ Real.exp (1 + N * -(1 / K)) := by
        rw [Real.exp_le_exp]
        have := div_le_div_of_nonneg_right c k₀.le
        have d : 1 / (K : ℝ) ≤ 1 := by rwa [div_le_one k₀]
        rw [sub_div] at this
        rw [mul_neg, mul_one_div]
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        gcongr
        exact Real.exp_one_lt_three.le

theorem up {K : ℕ} (h : IsUniformlyPositive K Ω) (a : V (Fin g)) {μ : ℝ} (m : ∀ l : Fin g → ℤ,
    μ ≤ ((fun i => (l i : ℝ)) + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ ((fun i => (l i : ℝ)) + a.1)) :
    ‖thetaChar Ω a‖ ≤ Real.exp (-μ) * (8 * K + 8) ^ g := by
  have z : Fin g → K ≠ 0 := fun i e => by
    have := h.2 (Pi.single i 1)
    simp [e] at this
    linarith
  rw [thetaChar, Transcendence.K.doubleLowerThreshold, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((hasSum_fin_product_real fun j => hasSum_geometric_two_sided K (round (a.1 j))).mul_left (Real.exp (-μ)))
    fun l => ?_).trans ?_
  · set x : Fin g → ℝ := fun i => l i with hx
    have e : (fun i => (l i : ℂ)) = hcLe2 x := by funext i; simp [hcLe2, hx]
    have e₂ : (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a + hcLe2 x ⬝ᵥ (Ω *ᵥ hcLe2 x + 2 • remaining_condition Ω a)).im =
        (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      rw [← im_mulVec_complexify, ← im_complexify_dotProduct, complexify_add]
      simp only [remaining_condition, two_smul, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_mulVec_symm h.1.1 (hcLe2 a.1) (hcLe2 x),
        complexify_dotProduct, Complex.add_im, Complex.ofReal_im]
      ring
    rw [e, ← ex_add2, norm_ex, e₂]
    have m₁ := m l
    rw [← hx] at m₁
    have m₂ := h.2 (x + a.1)
    have m₃ : 0 ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      simpa using h.1.2.posSemidef.dotProduct_mulVec_nonneg (x + a.1)
    have m₄ : (x + a.1) ⬝ᵥ (x + a.1) / K ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) :=
      div_le_of_le_mul₀ (by positivity) m₃ (by rwa [mul_comm])
    calc _ ≤ Real.exp (-μ + -((x + a.1) ⬝ᵥ (x + a.1) / K)) := by
          rw [Real.exp_le_exp]
          nlinarith [Real.two_le_pi]
      _ ≤ _ := by
          rw [Real.exp_add, dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
          gcongr with i
          exact gaussian_le_geometric (z i) (l i) (a.1 i)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    linarith [K.cast_nonneg (α := ℝ)]

theorem norm_thetaNull_le {K : ℕ} (h : IsUniformlyPositive K Ω) : ‖thetaNullVector r Ω‖ ≤ (8 * K + 8) ^ g := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simpa [thetaNullVector] using up h (withTensor (hpq2 b)) (μ := 0) fun l => h.1.2.posSemidef.dotProduct_mulVec_nonneg _

end diagonalEqualizer.K.IsFormulaDefinable

end
