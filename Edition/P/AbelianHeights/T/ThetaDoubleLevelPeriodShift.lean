/- Reading edition
Expresses level 2M theta functions as exponential factors times shifted level-two theta
functions and computes their transformation under even lattice period shifts, yielding
even-level theta data from level two.
-/

module
public import P.AbelianHeights.T.ThetaProportionalityLatticeTranslates
public import P.AbelianHeights.T.ThetaLatticeTranslation

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem add_mul_lt_two_mul {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def doubleLevelIndex (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : ThetaCharacteristic g 2) : ThetaCharacteristic g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), add_mul_lt_two_mul (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), add_mul_lt_two_mul (hb j) (c.2 j).isLt⟩)

private theorem quadratic_phase_split (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (u α z γ : Fin g → ℂ) :
    Real.pi * I * ((u + α) ⬝ᵥ τ *ᵥ (u + α)) + 2 * Real.pi * I * ((u + α) ⬝ᵥ (z + γ)) =
      (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + γ))) +
      (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + τ *ᵥ α + γ))) := by
  have h1 : α ᵥ* τ = τ *ᵥ α := by rw [← vecMul_transpose, hτ.eq]
  have hsym : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, h1, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

private theorem theta_double_level_eq_shift (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : ThetaCharacteristic g 2) :
    thetaSeries (2 * M) τ z (doubleLevelIndex M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        thetaSeries 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold thetaSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have hShiftEq : (fun j => (n j : ℂ) + (((doubleLevelIndex M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [doubleLevelIndex, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((doubleLevelIndex M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [doubleLevelIndex, Pi.add_apply]
    push_cast
    field_simp
  have hTranslateEq : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [hShiftEq, hw, hTranslateEq, quadratic_phase_split τ hτ]

private theorem weierstrass_point_int_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    periodVector2 τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • periodVector2 τ p q := by
  ext i
  simp only [periodVector2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def periodShiftPhase (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem even_dot_half_eq_int (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem theta_period_shift (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : ThetaCharacteristic g 2) :
    thetaSeries (2 * M) τ (z + periodVector2 τ (fun j => 2 * p j) (fun j => 2 * q j))
        (doubleLevelIndex M a b ha hb c) =
      exp (periodShiftPhase M τ z p q a b) *
        thetaSeries (2 * M) τ z (doubleLevelIndex M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [theta_translation_formula g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((doubleLevelIndex M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [doubleLevelIndex, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((doubleLevelIndex M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [doubleLevelIndex, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, even_dot_half_eq_int]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, even_dot_half_eq_int, h3, periodShiftPhase]
  push_cast
  ring

public theorem theta_even_level_from_level_two : thetaEvenLevelFromLevelTwo := by
  intro hPrimary hSecondary g N τ z z' hN hN2 hτ hProp
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, hKappaNe, hκ⟩ := hProp
  have hThetaScale : ∀ c, thetaSeries (2 * M) τ z' c = κ * thetaSeries (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : ThetaCharacteristic g 2),
      thetaSeries (2 * M) τ w (doubleLevelIndex M 0 0 (fun _ => hM) (fun _ => hM) c) =
        thetaSeries 2 τ w c := by
    intro w c
    rw [theta_double_level_eq_shift M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := hPrimary g τ z z' hτ ⟨κ, hKappaNe, funext fun c => by
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, hThetaScale]⟩
  have hZShift : z' = z + periodVector2 τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', weierstrass_point_int_smul]
    norm_num
  have hShiftAll : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (periodShiftPhase M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hSecondary g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have hThetaNe : thetaSeries (2 * M) τ z (doubleLevelIndex M a b ha hb c) ≠ 0 := by
      rw [theta_double_level_eq_shift M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := hThetaScale (doubleLevelIndex M a b ha hb c)
    rw [hZShift, theta_period_shift M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ hThetaNe this
  have hDivisible : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := hShiftAll 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := hShiftAll _ 0 ha (fun _ => hM)
      have e2 := hShiftAll 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨mP, hPEq⟩ := e2
      simp only [periodShiftPhase] at hm1 hPEq
      have hDotSingle : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = q j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hp1 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) = p j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hDotZero : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have hDotZeroP : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [hDotSingle, hDotZero, hDotZeroP] at hm1
      rw [hp1, hDotZero, hDotZeroP] at hPEq
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hQDivM : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have hPDivM : (p j : ℂ) / M = -mP := mul_left_cancel₀ hpi (by linear_combination -hPEq)
      rw [div_eq_iff hM'] at hQDivM hPDivM
      refine ⟨⟨m1, ?_⟩, ⟨-mP, ?_⟩⟩
      · exact_mod_cast (by rw [hQDivM]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [hPDivM]; push_cast; ring : (p j : ℂ) = M * (-mP : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (hDivisible j).1
  choose p' hp' using fun j => (hDivisible j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', weierstrass_point_int_smul, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end ArithmeticCore.AbelianHeights2
