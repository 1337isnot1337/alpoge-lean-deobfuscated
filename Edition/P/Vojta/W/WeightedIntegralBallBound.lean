/- Reading edition
Shows that if f/d² integrates to at most one and d ≤ M on a ball, then the integral of f
over the ball is at most M², and assembles an integral estimate.
-/

import P.Vojta.P.PolynomialBallIntegralLowerBound
import P.SurfaceInequalities.N.NewtonIdentityCoefficientBounds

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

open MeasureTheory in
private theorem ball_integral_le_sq_bound (f d : ℂ → ℝ) (c : ℂ) (ρ M y : ℝ) (hf : ∀ T, 0 ≤ f T)
    (hd : ∀ T ∈ Metric.ball c ρ, 0 < d T ∧ d T ≤ M) (h1 : ∫⁻ T, ENNReal.ofReal (f T / d T ^ 2) ≤ 1)
    (h2 : ENNReal.ofReal y ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (f T)) : y ≤ M ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)]
  refine h2.trans ((setLIntegral_mono' (g := fun T => ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (f T / d T ^ 2))
    measurableSet_ball fun T hT => ?_).trans ?_)
  · obtain ⟨d0, d1⟩ := hd T hT
    rw [← ENNReal.ofReal_mul (sq_nonneg M), ← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d0.le d1 2) (hf T)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right' ((setLIntegral_le_lintegral _ _).trans h1)

theorem weighted_integral_bound_holds : PolynomialBallIntegral := by
  intro T hF hE
  have hR : NewtonRootBoundStatement := newton_identity_bounds_holds
  obtain ⟨c, hcBounded, hM⟩ := PolynomialBallIntegral.uniform_ball_integral_lower_bound
  obtain ⟨B, hBSpec, hBMono, hB⟩ := hcBounded.bounded_val_inv.bound
  refine ⟨fun p => p.1 * (2 ^ p.1 / ((B (p.1 * p.2 * p.1 + 2) : ℝ) + 1)⁻¹) ^ p.2,
    by simp only [div_inv_eq_mul]; fun_prop, fun N m hm => ⟨_, rfl, by positivity, ?_⟩⟩
  have α0 : ∀ i : ℕ, (0 : ℝ) < 2 / (m * (i + 1 : ℕ)) := fun i => by positivity
  choose A hAPos11 eA hA using fun i : ℕ => hM (N * m * N) _ (α0 i).le
  obtain ⟨a, haDef⟩ : ∃ a, a = ((B (N * m * N + 2) : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < a := haDef ▸ by positivity
  have hk : ∀ i, a ^ 2 ≤ A i := fun i => by
    have hBNonneg : (0 : ℝ) ≤ B (N * m * N + 2) := Nat.cast_nonneg _
    have a1 : a ≤ 1 := haDef ▸ inv_le_one_of_one_le₀ (by linarith)
    have h1 := hB (N * m * N, 2 / (m * (i + 1 : ℕ)))
    have h2 : sz (2 / (m * (i + 1 : ℕ)) : ℝ) ≤ 2 := sz_le_iff_abs_le.2 (by
      rw [abs_of_pos (α0 i)]
      exact div_le_self zero_le_two (by exact_mod_cast Nat.mul_pos hm i.succ_pos))
    have h3 : (B (sz ((N * m * N, 2 / (m * (i + 1 : ℕ))) : ℕ × ℝ)) : ℝ) ≤ B (N * m * N + 2) :=
      Nat.cast_le.2 (hBMono (Nat.add_le_add_left h2 _))
    rw [← eA, abs_of_pos (inv_pos.2 (hAPos11 i))] at h1
    have h4 : a ≤ A i := haDef ▸ inv_le_of_inv_le₀ (hAPos11 i) (by linarith)
    nlinarith
  dsimp only
  rw [← haDef]
  clear haDef eA hM hB
  intro F K _ _ _ _ _ _ n C X Y s b σ hP φ hφ hm' Q hQ ρ hρ hd
  have hψ := ((((hF K X).2.2 Y).2.2 m).1 φ).1 hφ
  have hs := hP.le
  obtain ⟨-, e, e0, e1, e2⟩ := hE K Y s b hP.branch m _ hψ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨M, hM⟩ : ∃ M, M = ‖σ (∏ j, (Q.val Y.x - b j))‖ := ⟨_, rfl⟩
  have hMProd : M = ∏ j, ‖σ (Q.val Y.x - b j)‖ := by rw [hM, map_prod, norm_prod]
  have M0 : 0 < M := hMProd ▸ Finset.prod_pos fun j _ => hρ.trans_le (hd j)
  have key := (hR (place σ) e (fun i => (translateWitt Y ((φ * Y.D X.x ^ m * exists_conjugating Y b ^ m) ^ i)).eval (Q.val Y.x)) _ _
    ((2 ^ N * M / (a * ρ)) ^ m) (by positivity) e0 e1 e2 fun i hi => by
      obtain ⟨t1, t2⟩ := T.isolation Qbar K Y s b hP.branch m _ hψ (i + 1)
      have h1 := hm' Y (∏ j, (Polynomial.X - Polynomial.C (b j))) _ (i + 1) hP.rat i.succ_pos (t1.trans (by
        simp only [map_prod, map_sub, aeval_X, aeval_C, exists_conjugating, mul_pow (Y.D X.x), mul_assoc]))
      have h2 := hA i (Polynomial.map σ _) (σ (Q.val Y.x)) ρ (natDegree_map_le.trans (t2.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)))) hρ
      simp only [eval_map, eval₂_at_apply] at h2
      have h3 := ball_integral_le_sq_bound _ _ _ ρ (2 ^ N * M) _ (fun _ => by positivity) (fun z hz => by
        rw [mem_ball_iff_norm] at hz
        have q : ∀ j, 0 < ‖z - σ (b j)‖ ∧ ‖z - σ (b j)‖ ≤ 2 * ‖σ (Q.val Y.x - b j)‖ := fun j => by
          have u1 := hd j
          have hTriLeft := norm_sub_le_norm_sub_add_norm_sub z (σ (Q.val Y.x)) (σ (b j))
          have hTriRight := norm_sub_le_norm_sub_add_norm_sub (σ (Q.val Y.x)) z (σ (b j))
          rw [norm_sub_rev _ z] at hTriRight
          rw [map_sub] at u1 ⊢
          constructor <;> linarith
        simp only [eval₂_finset_prod, eval₂_sub, eval₂_X, eval₂_C, norm_prod]
        refine ⟨Finset.prod_pos fun j _ => (q j).1, (Finset.prod_le_prod₀ (fun j _ => (q j).1.le)
          fun j _ => (q j).2).trans ?_⟩
        rw [Finset.prod_mul_distrib, ← hMProd, Finset.prod_const, Finset.card_fin]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) M0.le) h1 h2
      rw [place_apply, ← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (α0 i), ← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_mul, mul_div_cancel₀ _ (by positivity), Real.rpow_two, div_pow,
        le_div_iff₀ (by positivity), mul_pow a]
      refine le_trans ?_ h3
      rw [mul_left_comm, mul_assoc (A i)]
      exact mul_le_mul_of_nonneg_right (hk i) (by positivity)).1 (by simp)
  rw [place_apply, map_mul, map_pow, norm_mul, norm_pow, ← hM, ← le_div_iff₀ (by positivity)] at key
  refine (mul_le_mul_of_nonneg_right key (by positivity)).trans (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)))
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : indexWeight Y ≤ N)) (by positivity))
  simp only [div_pow, mul_pow]
  field_simp

end ArithmeticCore.Vojta
