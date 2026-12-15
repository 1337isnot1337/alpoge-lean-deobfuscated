/- Reading edition
Develops closure lemmas showing sums, products, powers and factorials of Ackermann-bounded
quantities stay Ackermann-bounded, bounds the discriminant error term, and uses them to
prove the height constant is at most ack 40.
-/

module

public import P.AbelianHeights.A.AckermannHeightBoundAssembly

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open Finset

private lemma lt_two_pow_self2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma two_pow_sq_le_ack_twenty_six (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have hEightFactor : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, hEightFactor]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma ack_twenty_six_le_ack_step {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma le_ack_of_two_pow_sq_bound {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((two_pow_sq_le_ack_twenty_six _).trans (ack_twenty_six_le_ack_step le_rfl))

private lemma pow_le_two_pow_sq {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (lt_two_pow_self2 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma add_le_ack_twenty_seven {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  le_ack_of_two_pow_sq_bound ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (lt_two_pow_self2 _).le

private lemma mul_le_ack_twenty_seven {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  le_ack_of_two_pow_sq_bound ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (lt_two_pow_self2 _).le

private lemma pow_le_ack_of_lt_shift {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  le_ack_of_two_pow_sq_bound ha hb h₁ h₂ fun _ ha hb => pow_le_two_pow_sq ha hb

private lemma factorial_le_ack_twenty_seven {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  le_ack_of_two_pow_sq_bound ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (pow_le_two_pow_sq ha ha)

private lemma le_ack_twenty_seven_of_ack_le {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (ack_twenty_six_le_ack_step (hu.trans (ack_mono_right 27 (by omega)))))

private lemma le_ack_twenty_seven_base {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma le_ack_forty_of_le_ack_twenty_seven {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma abs_discriminant_error_le (D d : ℕ) :
    |discriminantErrorTerm D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold discriminantErrorTerm
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma ceil_theta_height_constant_le {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈thetaHeightConstant N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have hOneLeA : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hAPos : (0 : ℝ) < A := by linarith
  have hbPos : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ hAPos]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one hAPos]; exact hOneLeA
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt hbPos.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have hNegLogLe : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have hLogALeK : Real.log A ≤ K :=
    (Real.log_le_self hAPos.le).trans (by exact_mod_cast hA)
  have hLogNatLe : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold thetaHeightConstant
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem height_constant_ack_bound_proof : HeightConstantAckermannBound := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr hMFirstBound hCLower hLFirstBound hLSecondBound hRAuxiliary bN hValDeltaLe hPresDegBound g n d
  unfold shiftedAck at hMFirstBound hCLower hLFirstBound hLSecondBound hRAuxiliary bN hValDeltaLe hPresDegBound
  dsimp only [heightBoundConstant]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := torsionFieldDegreeBound2 M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈thetaHeightConstant N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have hdPrimeBound : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((hCLower g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (ceil_theta_height_constant_le ((bN g M).trans (ack_le_ack hr le_rfl))
            ((hValDeltaLe g M).trans (ack_le_ack hr le_rfl)) (hPresDegBound g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ hdPrimeBound)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hWeightedBound : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |discriminantErrorTerm D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈thetaHeightConstant N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |discriminantErrorTerm D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (abs_discriminant_error_le D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈thetaHeightConstant N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (hWeightedBound.trans (Nat.cast_le.mpr (le_ack_forty_of_le_ack_twenty_seven (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have hn : n ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have hd : d ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have hEightFactor : 8 ≤ ack 27 (x + 0) := le_ack_twenty_seven_base (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    le_ack_twenty_seven_of_ack_le hr (hMFirstBound g n) (le_ack_twenty_seven_base (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    le_ack_twenty_seven_of_ack_le hr (hLFirstBound g) (le_ack_twenty_seven_base (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    le_ack_twenty_seven_of_ack_le hr (hLSecondBound g) (le_ack_twenty_seven_base (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    le_ack_twenty_seven_of_ack_le hr (hRAuxiliary g) (le_ack_twenty_seven_base (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    mul_le_ack_twenty_seven (mul_le_ack_twenty_seven hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have hLLRSqBound : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    mul_le_ack_twenty_seven hP hP (by norm_num) (by norm_num)
  have hMLLRBound : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    mul_le_ack_twenty_seven hM₁ hLLRSqBound (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := mul_le_ack_twenty_seven hEightFactor hMLLRBound (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := pow_le_ack_of_lt_shift hMb h2 (by norm_num) (by norm_num)
  have hFourMSqBound : 4 * M ^ 2 ≤ ack 27 (x + 8) := mul_le_ack_twenty_seven h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := mul_le_ack_twenty_seven h2 hg (by norm_num) (by norm_num)
  have hFourMSqPowBound : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    pow_le_ack_of_lt_shift hFourMSqBound h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    factorial_le_ack_twenty_seven hFourMSqPowBound (by norm_num)
  have hDMulBound : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := mul_le_ack_twenty_seven hd hFourMSqBound (by norm_num) (by norm_num)
  have hFactMulBound : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    mul_le_ack_twenty_seven hfac hDMulBound (by norm_num) (by norm_num)
  have hDBound : D ≤ ack 27 (x + 12) := by
    rw [hD, torsionFieldDegreeBound2]
    exact add_le_ack_twenty_seven hFactMulBound hFourMSqBound (by norm_num) (by norm_num)
  have hDdBound : D * d ≤ ack 27 (x + 13) := mul_le_ack_twenty_seven hDBound hd (by norm_num) (by norm_num)
  have hGMBound : g + M ≤ ack 27 (x + 7) := add_le_ack_twenty_seven hg hMb (by norm_num) (by norm_num)
  have hGMFiveBound : g + M + 5 ≤ ack 27 (x + 8) := add_le_ack_twenty_seven hGMBound h5 (by norm_num) (by norm_num)
  have hKBound : K ≤ ack 27 (x + 9) := le_ack_twenty_seven_of_ack_le le_rfl le_rfl hGMFiveBound (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := factorial_le_ack_twenty_seven hKBound (by norm_num)
  have hFourGBound : 4 * g ≤ ack 27 (x + 1) := mul_le_ack_twenty_seven h4 hg (by norm_num) (by norm_num)
  have hKFactPowBound : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    pow_le_ack_of_lt_shift hKf hFourGBound (by norm_num) (by norm_num)
  have hKMulFactBound : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    mul_le_ack_twenty_seven hKBound hKFactPowBound (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    add_le_ack_twenty_seven hKMulFactBound hKBound (by norm_num) (by norm_num)
  have hFactorialProductBound : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    mul_le_ack_twenty_seven hDdBound hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := add_le_ack_twenty_seven hg hn (by norm_num) (by norm_num)
  have hGNMBound : g + n + M ≤ ack 27 (x + 7) := add_le_ack_twenty_seven hgn hMb (by norm_num) (by norm_num)
  have hGNMDegreeBound : g + n + M + D * d ≤ ack 27 (x + 14) :=
    add_le_ack_twenty_seven hGNMBound hDdBound (by norm_num) (by norm_num)
  have hGNMDegreeFiveBound : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    add_le_ack_twenty_seven hGNMDegreeBound h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := le_ack_twenty_seven_of_ack_le le_rfl le_rfl hGNMDegreeFiveBound (by norm_num)
  have hQSumBound : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    add_le_ack_twenty_seven hQb hFactorialProductBound (by norm_num) (by norm_num)
  have hDdSuccBound : D * d + 1 ≤ ack 27 (x + 14) := add_le_ack_twenty_seven hDdBound h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    mul_le_ack_twenty_seven hDdSuccBound hQSumBound (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := factorial_le_ack_twenty_seven hDBound (by norm_num)
  have hDAddFactorialBound : D + D.factorial ≤ ack 27 (x + 14) := add_le_ack_twenty_seven hDBound hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    mul_le_ack_twenty_seven hDdBound hDAddFactorialBound (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := add_le_ack_twenty_seven hg h1 (by norm_num) (by norm_num)
  have hGSuccProdBound : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    mul_le_ack_twenty_seven hg1 hdisc (by norm_num) (by norm_num)
  exact add_le_ack_twenty_seven hGSuccProdBound hS (by norm_num) (by norm_num)

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
