/- Reading edition
Bounds dyadic sums of a slope functional along arithmetic progressions of fiber
parameters, using a splitting of a range sum into blocks and a telescoping comparison of
successive dyadic levels.
-/

module
public import P.ZeroEstimates.P.ProgressionSlopeIncrementBound

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mod_matrix_one_eq_selection_mul_evalRow (u : ℤ) (P N : ℕ) :
    remainderMatrix (progressionRootPolynomial u P 1) 1 N = selectionMatrix ℤ (fun _ : Fin 1 => ()) * evalRow ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : progressionRootPolynomial u P 1 = Polynomial.X - Polynomial.C u := by
    simp [progressionRootPolynomial]
  have hr : (r : ℕ) = 0 := by omega
  simp only [remainderMatrix, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, selectionMatrix, evalRow]

theorem pow_unit_eq_map_selectionMatrix (n : T.Sub Unit) : n.pow (Fin 1) = n.map (selectionMatrix ℤ (fun _ : Fin 1 => ())) := by
  have hEF : selectionMatrix ℤ (fun _ : Fin 1 => ()) * selectionMatrix ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, selectionMatrix]
  have hFE : selectionMatrix ℤ (fun _ : Unit => (0 : Fin 1)) * selectionMatrix ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, selectionMatrix]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse hEF hFE, SubmoduleModel.Sub.pow_eq_finset_inf_comap]
  simp

theorem tau_two_le_two_mul_deg {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    tau2 b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hLamAtTwo := remainder_rel_lower_bound b hE hn hon hNLeTensorPow G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.closure3 Unit hn
  have hFE : selectionMatrix ℤ (fun _ : Unit => (0 : Fin 1)) * selectionMatrix ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, selectionMatrix]
  have hLamSuccEq : lam b n E G (k + 1) u 2 =
      (T.rel ((cut2 b n E (G.S (k + 1))).map (remainderMatrix (progressionRootPolynomial u P 1) 1 (k + 1)))
        (T.scale2 2 (n.pow (Fin 1)))).toReal := by
    rw [mod_matrix_one_eq_selection_mul_evalRow, ← SubmoduleModel.Sub.map_map2, pow_unit_eq_map_selectionMatrix, Closed2.shift_map 2 _ hC,
      rel_map_eq _ _ hFE]
    rfl
  unfold tau2
  rw [hLamSuccEq]
  push_cast at hLamAtTwo
  linarith

theorem sum_range_mul_eq_sum_sum_fin (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem sum_tau_dyadic_diff_le {P : ℕ} (hP : P.Prime) (hPadicScaling : T.isPadicScaling P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (hiLeK : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (tau2 b n E G N (v + P * j) (2 ^ (i + 1)) - tau2 b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, hJEqPow⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [hJEqPow, ← pow_add]; congr 1; omega
  have hJLeN : J ≤ N := hJEqPow ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have hTwiceJEqPow : 2 * J = 2 ^ i := by
    rw [hJEqPow, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (interpolationDenominator P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padicValNat_denom_le_two_mul hP J).1
    have h2 : padicValNat P (interpolationDenominator P J) ≤ 2 ^ i := hTwiceJEqPow ▸ h1
    exact_mod_cast h2
  rw [hsplit, sum_range_mul_eq_sum_sum_fin]
  have hBlockSum : ∀ m : ℕ, ∑ r : Fin J,
      (tau2 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        tau2 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := sum_tau_increment_le_scale_mul_degree b hP hPadicScaling hE hn hon hNLeTensorPow G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel hJLeN] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have hBlockIndexEq : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [hBlockIndexEq, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => hBlockSum m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hiLeK]

theorem sum_tau_pow_succ_le {P : ℕ} (hP : P.Prime) (hPadicScaling : T.isPadicScaling P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), tau2 b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), tau2 b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using tau_two_le_two_mul_deg b hP.pos hE hn hon hNLeTensorPow G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := sum_tau_dyadic_diff_le b hP hPadicScaling hE hn hon hNLeTensorPow G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), tau2 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), tau2 b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (tau2 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - tau2 b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end ZeroEstimates.Field.SlopeEstimates
