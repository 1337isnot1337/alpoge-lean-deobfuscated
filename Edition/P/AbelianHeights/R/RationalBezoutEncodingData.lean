/- Reading edition
Encodes a nonzero rational with coprime numerator and denominator, the prime-set part of
the numerator, and Bézout coefficients into six integers with log heights bounded by twice
the height plus one.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Height AtlasAssembly

private theorem primeSetPart_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (primeSetPart S A : ℤ) ∣ A := by
  unfold primeSetPart
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' hNeQ
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr hNeQ)).pow

private theorem prime_power_product_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < primeSetPart S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem integer_log_height_le_two_log_add_one {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    ArithmeticCore.integerLogHeight x ≤ 2 * Real.log N + 1 := by
  unfold ArithmeticCore.integerLogHeight
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have hLogXLe : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at hLogXLe
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem exists_ratio_bezout_data (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = primeSetPart S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, ArithmeticCore.integerLogHeight (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (primeSetPart S A : ℤ) with hu
  have hANeZero : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have hBPos : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have huPos : 0 < u := by rw [hu]; exact_mod_cast prime_power_product_pos hS A
  have huDvdA : u ∣ A := primeSetPart_dvd hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := huDvdA
  have hCoprimeUB : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := hCoprimeUB
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have hBezout : l * B + m * u = 1 := by
    have hDivMod : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * hDivMod
  have hLNonneg : 0 ≤ l := Int.emod_nonneg b huPos.ne'
  have hlu : l < u := Int.emod_lt_of_pos b huPos
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have hA1NeZero : A₁ ≠ 0 := by
    rintro rfl
    exact hANeZero (by rw [hA₁, mul_zero])
  have hAbsAFactor : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos huPos]
  have hOneLeAbsAOne : 1 ≤ |A₁| := Int.one_le_abs hA1NeZero
  have hULeAbsA : u ≤ |A| := by nlinarith
  have hA1LeAbsA : |A₁| ≤ |A| := by nlinarith
  have hAbsMLeB : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos huPos]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], hBPos, hcop, ?_, rfl, hA₁, hBezout, hLNonneg, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have hAbsALe : |A| ≤ 2 * (N : ℤ) := by linarith
    have hAbsBLe : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos hBPos]; linarith
    have hAbsULe : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos huPos]; linarith
    have hAbsA1Le : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have hAbsLLe : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg hLNonneg]; linarith
    have hAbsMLe : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine integer_log_height_le_two_log_add_one hN1 ?_
    fin_cases i
    exacts [hAbsALe, hAbsBLe, hAbsULe, hAbsA1Le, hAbsLLe, hAbsMLe]

theorem ratio_bezout_encoding_exists : RatioBezoutEncodingBound := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, hValBounds, h7, hAuxBound, hGrowth⟩ := exists_ratio_bezout_data X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, hGrowth⟩⟩
  unfold encodesRatioBezoutData
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, hValBounds, h7, hAuxBound⟩

end ArithmeticCore.AbelianHeights2
