/- Reading edition
Shows that bounded domain inputs yield the full scaled datum, including bounds on the
Killing matrix, its inverse and its adjugate, at an Ackermann-based scale.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H.G
open PureShimura2 PureShimura2.H PureShimura2.FinitenessEstimates Matrix PureShimuraBounds2.K
open Siegel2.uniformHeightOrSubspace (Control)
variable {s : Sc} {i j n : ℕ} {D : Datum2}
theorem traceOrthogonalCenter {R : ℕ} (h : hzPrimeBound D R) : Z (hcLe3 (Setup6.hundred_le_lam h.hundred_le_lam (j := 6))) D := by
  have : levelPowerOperator (hcLe3 h.hundred_le_lam) D.n 0 := ⟨h.sz.1⟩
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : ℕ, levelPowerOperator (hcLe3 h.hundred_le_lam) a 3 ∧ 1 ≤ (a : ℤ) ∧ ∀ i j, |killingMatrix2 D.L ℤ i j| ≤ a := ⟨D.n * D.n * (R * R) + 1, ⟨le_affineLineGrading_of_le _ _ _⟩,
    by push_cast; exact le_add_of_nonneg_left (by positivity), fun i j => by
      have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (h.sz.2 i j k))
      change |∑ k, ∑ l, D.L.c i k l * D.L.c j l k| ≤ _
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le (mul_le_mul (c i k l) (c j l k) (abs_nonneg _)
          R.cast_nonneg)))).trans ?_
      simp [mul_assoc]⟩
  have d : ∀ M : SquareMatrix D.n ℤ, (∀ i j, |M i j| ≤ a) → |M.det| ≤ A 5 R := fun M m => (Matrix.det_le (abv := AbsoluteValue.abs) m).trans (by
    rw [Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast le_affineLineGrading_of_le (hcLe3 h.hundred_le_lam) (D.n.factorial * a ^ D.n) 5)
  have hAdjBound : ∀ i j, |(killingMatrix2 D.L ℤ).adjugate i j| ≤ A 5 R := fun i j => adjugate_apply (killingMatrix2 D.L ℤ) i j ▸ d _ fun k l => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [a2, zero_le_one.trans a2, a3 k l]
  have u : (A 5 R : ℤ) ≤ A 6 R := Int.ofNat_le.2 (Setup6.ack_iterate_mono_index (by decide))
  have k : ∀ (K : Type) [NormedField K], (∀ x : ℤ, ‖(x : K)‖ = |(x : ℝ)|) → Control (A 6 R) (killingMatrix2 D.L K) ∧ Control (A 6 R) (killingMatrix2 D.L K)⁻¹ :=
    fun K _ e => ⟨fun i j => (e _).trans_le (by exact_mod_cast (a3 i j).trans (Int.ofNat_le.2 (le_affineLineGrading_of_le (hcLe3 h.hundred_le_lam) a 6))), fun i j => by
      rw [show killingMatrix2 D.L K = (Int.castRingHom K).mapMatrix (killingMatrix2 D.L ℤ) from rfl, inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((e _).trans_le (by exact_mod_cast (hAdjBound i j).trans u))
      rw [eq_intCast, e]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1
        ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℝ) D.mem))))⟩
  refine ⟨h.up (Setup6.standardProductBasis le_rfl), k ℝ fun _ => rfl, k ℂ Complex.norm_intCast, fun i j => ?_,
    ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le ((d _ a3).trans u))⟩⟩
  change |((_ * _ : ℤ) : ℝ)| ≤ A 6 R
  exact_mod_cast (abs_mul _ _).trans_le ((mul_le_mul (d _ a3) (hAdjBound i j) (abs_nonneg _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast Setup6.segmentProfile h.hundred_le_lam le_rfl le_rfl))
end PureShimuraBounds2.H.G
