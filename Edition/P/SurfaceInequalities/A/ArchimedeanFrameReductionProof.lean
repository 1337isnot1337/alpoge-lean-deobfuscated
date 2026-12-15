/- Reading edition
Proves the archimedean frame reduction, using a lemma that bounds a ball integral by M²
when the weight is controlled by an integral of f divided by d².
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

open MeasureTheory in
private theorem le_sq_of_weighted_lintegral_le_one (f d : ℂ → ℝ) (c : ℂ) (ρ M y : ℝ) (hf : ∀ T, 0 ≤ f T)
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

theorem archimedean_reduction : ArchimedeanEvaluationBoundReduction := by
  intro T hF hR hE hM N m hm
  have α0 : ∀ i : ℕ, (0 : ℝ) < 2 / (m * (i + 1 : ℕ)) := fun i => by positivity
  choose A hAPos12 hA using fun i : ℕ => hM (N * m * N) _ (α0 i).le
  obtain ⟨k, hk⟩ := Finite.exists_min fun i : Fin (N + 1) => A i
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, a ^ 2 = A k := ⟨_, Real.sqrt_pos.2 (hAPos12 k), Real.sq_sqrt (hAPos12 k).le⟩
  refine ⟨N * (2 ^ N / a) ^ m, by positivity, ?_⟩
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
      have h3 := le_sq_of_weighted_lintegral_le_one _ _ _ ρ (2 ^ N * M) _ (fun _ => by positivity) (fun z hz => by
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
        le_div_iff₀ (by positivity), mul_pow a, ha]
      refine le_trans ?_ h3
      rw [mul_left_comm, mul_assoc (A i)]
      exact mul_le_mul_of_nonneg_right (hk ⟨i, by omega⟩) (by positivity)).1 (by simp)
  rw [place_apply, map_mul, map_pow, norm_mul, norm_pow, ← hM, ← le_div_iff₀ (by positivity)] at key
  refine (mul_le_mul_of_nonneg_right key (by positivity)).trans (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)))
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : indexWeight Y ≤ N)) (by positivity))
  simp only [div_pow, mul_pow]
  field_simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
