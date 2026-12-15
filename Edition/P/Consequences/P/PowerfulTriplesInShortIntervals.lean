/- Reading edition
Uses a separable cubic encoding three shifted integers to exclude triples of powerful
numbers in sufficiently large short intervals under a polynomial bound hypothesis.
-/

module
public import P.Consequences.U.UniformHomogenizedRadicalEstimate
public import P.Consequences.P.PowerfulTriplesAndBinaryFormBounds
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace ArithmeticResults

open Real Polynomial StatementData NumberField

def NoPowerfulTripleInShortInterval (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (IsPowerful (m₁ : ℤ) ∧ IsPowerful (m₂ : ℤ) ∧ IsPowerful (m₃ : ℤ))

def powerfulGapExponentParam (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def powerfulGapThreshold (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma powerful_mul {x y : ℤ} (hx : IsPowerful x) (hy : IsPowerful y) :
    IsPowerful (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma one_le_naturalRadical (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma radical_sq_le_natAbs_of_powerful {x : ℤ} (hx0 : x ≠ 0) (hx : IsPowerful x) :
    abcRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold abcRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def shiftedTripleCubic (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma shiftedTripleCubic_natDegree (a b : ℤ) : (shiftedTripleCubic a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma shiftedTripleCubic_eval (a b m : ℤ) : (shiftedTripleCubic a b).eval m = m * (m + a) * (m + b) := by
  simp [shiftedTripleCubic, Cubic.toPoly]
  ring

private lemma homogenized_eval_one (f : ℤ[X]) (m : ℤ) : homogenizedEval2 f m 1 = f.eval m := by
  rw [homogenizedEval2, eval_eq_sum_range]
  simp

private lemma shiftedTripleCubic_map_separable {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((shiftedTripleCubic a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (shiftedTripleCubic a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [shiftedTripleCubic, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma shiftedTripleCubic_coeff_abs_le {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(shiftedTripleCubic a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [shiftedTripleCubic, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [shiftedTripleCubic, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [shiftedTripleCubic, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [shiftedTripleCubic, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [shiftedTripleCubic, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem no_powerful_triple_of_poly_bound {M : ℕ → ℕ → ℕ} (h : UniformBinaryFormRadicalBound M) :
    NoPowerfulTripleInShortInterval (powerfulGapExponentParam M) (powerfulGapThreshold M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, hStep16⟩
  set A : ℕ := M 3 3 with hADef
  have hE : ((powerfulGapExponentParam M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [powerfulGapExponentParam, hADef]
    push_cast
    ring
  set η : ℝ := 1 / ((powerfulGapExponentParam M : ℝ) + 1) with hη
  have hNonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hEta : 0 < η := by rw [hη, hE]; positivity
  have hEtaMul : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have hEtaLe : η ≤ 1 := by nlinarith
  have hEtaApprox : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have hLogTwo : 0 < log 2 := log_pos (by norm_num)
  have hLogTwoLeThree : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have hXZero : 0 < powerfulGapThreshold M := by unfold powerfulGapThreshold; positivity
  have hX1 : (1 : ℝ) ≤ powerfulGapThreshold M := by exact_mod_cast hXZero
  have hLogXLe : log (powerfulGapThreshold M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [powerfulGapThreshold, hADef]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have hOneLeX4 : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have htLower : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have hProductEq6 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have hDiffPowLt : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow hOneLeX4 hEta.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le hOneLeX4 hEtaLe
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with hHDef
  have hErrorBound : (H : ℤ) = 2 * b ^ 2 := by
    rw [hHDef, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have hEntropyLe : 2 ≤ H := by rw [hHDef]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have hHeightEq3 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have hHAux12 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast hErrorBound
    have hNonneg6 : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [hHAux12]
    nlinarith
  have hHNonneg : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * homogenizedEval2 (shiftedTripleCubic a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, homogenized_eval_one, shiftedTripleCubic_eval, ha, hb]
    push_cast
    ring
  have hNBound : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (shiftedTripleCubic a b) (shiftedTripleCubic_map_separable ha0 hab) H 3 hEntropyLe
    (fun i => hErrorBound ▸ shiftedTripleCubic_coeff_abs_le ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast hNBound)
  rw [hN, Int.natAbs_natCast, shiftedTripleCubic_natDegree] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left htLower]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (abcRadical (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := one_le_naturalRadical (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have hPowBound8 : IsPowerful ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact powerful_mul (powerful_mul p1 p2) hStep16
  have hsq := radical_sq_le_natAbs_of_powerful (by exact_mod_cast hNBound) hPowBound8
  rw [Int.natAbs_natCast] at hsq
  have hSqrtNonneg : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have hmThreeBound : (m₃ : ℝ) ≤ 2 * t := by linarith
  have hMaxLast : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) hmThreeBound (by positivity) (by positivity)
  have hGoodScale : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have hLBound : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [hLogXLe] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log hHNonneg hHeightEq3
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 hNonneg
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL hEta.le) hNonneg
  have h6 : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) hGoodScale
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have hAuxBound : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right hEtaApprox (show 0 ≤ L from log_nonneg htLower)
    linarith only [this]
  have hGrowth : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left hLogTwoLeThree hNonneg
  linarith only [h1, h2, h5, h6, h7, hAuxBound, hGrowth, hLBound, hLogTwo]

theorem powerful_gap_parameters_mono {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    powerfulGapExponentParam M ≤ powerfulGapExponentParam M' ∧
      powerfulGapThreshold M ≤ powerfulGapThreshold M' := by
  have h := hMM' 3 3
  refine ⟨by unfold powerfulGapExponentParam; omega, ?_⟩
  unfold powerfulGapThreshold
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem exists_powerful_gap_exponent {E X₀ : ℕ}
    (h : NoPowerfulTripleInShortInterval E X₀) : PowerfulTripleGap :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end ArithmeticResults
