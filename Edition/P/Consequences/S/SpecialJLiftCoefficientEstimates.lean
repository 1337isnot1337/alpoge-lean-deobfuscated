/- Reading edition
Derives coefficient estimates for polynomial families of adapted lifts at j = 0 and 1728
using the differential equation and explicit factorial divisibility bounds.
-/

module
public import P.Consequences.A.AdaptedLiftCoefficientRecurrence

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private theorem map_power_series_derivative {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : R⟦X⟧) : map f (derivative φ) = derivative (map f φ) := by
  ext n
  simp [coeff_derivative]

private theorem map_comm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (φ : R⟦X⟧) : map f (adaptedLiftResidual (j₀ : R) φ) = adaptedLiftResidual (j₀ : S) (map f φ) := by
  simp only [adaptedLiftResidual, map_sub, map_add, map_mul, map_pow, map_ofNat, map_X, map_intCast,
    map_power_series_derivative]

private theorem universal_adapted_lift_identities (j₀ : ℤ) (p : ℕ → Polynomial ℚ)
    (hp : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      IsNormalizedSchwarzianSolution (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) :
    constantCoeff (PowerSeries.mk p) = 0 ∧ coeff 1 (PowerSeries.mk p) = Polynomial.X ∧
      adaptedLiftResidual (j₀ : Polynomial ℚ) (PowerSeries.mk p) = 0 := by
  set ι := algebraMap (Polynomial ℚ) (RatFunc ℚ) with iota3
  have hι : Function.Injective ι := RatFunc.algebraMap_injective ℚ
  have hAuxBound6 : (PowerSeries.mk fun n => Polynomial.aeval (RatFunc.X : RatFunc ℚ) (p n)) =
      map ι (PowerSeries.mk p) := by
    ext n
    rw [coeff_mk, coeff_map, coeff_mk, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply]
  obtain ⟨h0, h1, h2⟩ := hp (RatFunc ℚ) RatFunc.X RatFunc.X_ne_zero
  rw [hAuxBound6] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · apply hι
    rw [map_zero, ← h0, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map]
  · apply hι
    rw [← coeff_map, h1, RatFunc.algebraMap_X]
  · apply map_injective ι hι
    rw [map_comm, map_zero, adaptedLiftResidual, h2 _ _ rfl rfl, sub_self]

private theorem recurrence_factor_at_zero (m : ℕ) :
    adaptedLiftRecurrenceFactor 0 (m + 2) =
      ((2 ^ 25 * 3 ^ 10 * ((m + 1) * (3 * m + 2) * (3 * m + 4)) : ℕ) : ℤ) := by
  simp only [adaptedLiftRecurrenceFactor]
  push_cast
  ring

private theorem recurrence_factor_at_1728 (m : ℕ) :
    adaptedLiftRecurrenceFactor 1728 (m + 2) =
      ((2 ^ 23 * 3 ^ 12 * ((m + 1) * (2 * m + 1) * (2 * m + 3)) : ℕ) : ℤ) := by
  simp only [adaptedLiftRecurrenceFactor, show ((1728 : ℤ) = 0) = False by norm_num, reduceIte]
  push_cast
  ring

private theorem eight_sixty_four_dvd_six_mul_factorial (n : ℕ) (hn : 2 ≤ n) : 2 ^ 5 * 3 ^ 3 ∣ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ∣ (3 * n + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hOneFortyFour : 144 ∣ (7 : ℕ).factorial := by decide
  have : 6 * 144 ∣ 6 * (3 * n + 1).factorial := Nat.mul_dvd_mul_left 6 (hOneFortyFour.trans h7)
  simpa using this

private theorem triple_product_dvd_factorial_cube (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ 3 * n + 1) (hb' : b ≤ 3 * n + 1) (hc' : c ≤ 3 * n + 1) :
    a * b * c ∣ (6 * (3 * n + 1).factorial) ^ 3 := by
  have hF : (3 * n + 1).factorial ∣ 6 * (3 * n + 1).factorial := dvd_mul_left _ _
  rw [pow_three, ← mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul ((Nat.dvd_factorial ha ha').trans hF)
    ((Nat.dvd_factorial hb hb').trans hF)) ((Nat.dvd_factorial hc hc').trans hF)

private theorem recurrence_factor_ne_zero_and_dvd (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (N n : ℕ) (hN : 2 ≤ N)
    (hNatCast : N ≤ n) : adaptedLiftRecurrenceFactor j₀ N ≠ 0 ∧
      adaptedLiftRecurrenceFactor j₀ N ∣ ((6 * (3 * n + 1).factorial : ℕ) : ℤ) ^ 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hb := eight_sixty_four_dvd_six_mul_factorial n (by omega)
  have h5 : (2 ^ 5 * 3 ^ 3) ^ 5 ∣ (6 * (3 * n + 1).factorial) ^ 5 := pow_dvd_pow_of_dvd hb 5
  have hsplit : (6 * (3 * n + 1).factorial) ^ 8 =
      (6 * (3 * n + 1).factorial) ^ 5 * (6 * (3 * n + 1).factorial) ^ 3 := by ring
  rw [← Nat.cast_pow]
  rcases hj with rfl | rfl
  · rw [recurrence_factor_at_zero]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (triple_product_dvd_factorial_cube n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨3 ^ 5, by norm_num⟩
  · rw [recurrence_factor_at_1728]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (triple_product_dvd_factorial_cube n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨2 ^ 2 * 3 ^ 3, by norm_num⟩

private theorem factorial_bounds (n : ℕ) (hn : 2 ≤ n) :
    30240 ≤ 6 * (3 * n + 1).factorial ∧ n + 2 ≤ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ≤ (3 * n + 1).factorial := Nat.factorial_le (by omega)
  have hs : 3 * n + 1 ≤ (3 * n + 1).factorial := Nat.self_le_factorial _
  have : (7 : ℕ).factorial = 5040 := by decide
  constructor <;> omega

private theorem adapted_lift_coeff_bound_up_to (hR : AdaptedLiftCoeffRecurrence) (hW : ScaledCoeffBoundRules) (hD : TruncatedResidualCoeffBound)
    (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧) (hj : j₀ = 0 ∨ j₀ = 1728) (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ = Polynomial.X) (hE : adaptedLiftResidual (j₀ : Polynomial ℚ) φ = 0) (n : ℕ)
    (hn : 2 ≤ n) : ∀ N, 2 ≤ N → N ≤ n →
      HasScaledCoeffBound (6 * (3 * n + 1).factorial) (100 * ((N : ℤ) - 1) - 50) (coeff N φ) := by
  obtain ⟨hDegreeInput10, hH2⟩ := factorial_bounds n hn
  obtain ⟨hmono, -, -, -, -, -, hneg, -, hDivEq2, hCubeMono, -, -⟩ :=
    hW (6 * (3 * n + 1).factorial) (by omega)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN hNatCast
  have hrec := hR (Polynomial ℚ) j₀ φ N hj hN h0
  rw [hE, map_zero, h1] at hrec
  have hB := hD (6 * (3 * n + 1).factorial) N j₀ φ hj hN hDegreeInput10 (by omega) h0 h1
    (fun k hk hkLe => ih k hkLe hk (by omega))
  have heq : Polynomial.C ((adaptedLiftRecurrenceFactor j₀ N : ℤ) : ℚ) * (Polynomial.X ^ 3 * coeff N φ) =
      -coeff (N + 1) (adaptedLiftResidual (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)) := by
    rw [Polynomial.C_eq_intCast]
    linear_combination -hrec
  obtain ⟨hLBound, hLocal⟩ := recurrence_factor_ne_zero_and_dvd j₀ hj N n hN hNatCast
  have hStep17 := hDivEq2 _ 8 _ _ hLBound hLocal (heq ▸ hneg _ _ hB)
  exact hmono _ _ _ (by push_cast; omega) (hCubeMono _ _ hStep17)

theorem adapted_lift_coeff_bound_reduction : AdaptedLiftBoundsOfRecurrence := by
  intro hR hW hD j₀ p hj _ hp n
  obtain ⟨h0, h1, hE⟩ := universal_adapted_lift_identities j₀ p hp
  have hEntropyLe : 2 ≤ 6 * (3 * n + 1).factorial := by
    have := Nat.factorial_pos (3 * n + 1)
    omega
  obtain ⟨-, hZeroTerm, hX, -, -, -, -, -, -, -, -, hfin⟩ := hW _ hEntropyLe
  have hPowBound8 : ∀ a b : ℕ, a ≤ b →
      (6 * (3 * n + 1).factorial) ^ a ≤ (6 * (3 * n + 1).factorial) ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by omega) hab
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · have hp0 : p 0 = 0 := by simpa using h0
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 0) (p 0) (by rw [hp0]; exact hZeroTerm 0) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (hPowBound8 _ _ (by omega))⟩
  · have hp1 : p 1 = Polynomial.X := by simpa using h1
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 1) (p 1) (by rw [hp1]; exact hX) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (hPowBound8 _ _ (by omega))⟩
  · have hComp2 := adapted_lift_coeff_bound_up_to hR hW hD j₀ (PowerSeries.mk p) hj h0 h1 hE n hn n hn le_rfl
    rw [coeff_mk] at hComp2
    have hGrowthBound : HasScaledCoeffBound (6 * (3 * n + 1).factorial) ((100 * n - 150 : ℕ) : ℤ) (p n) := by
      convert hComp2 using 2
      push_cast [Nat.cast_sub (by omega : 150 ≤ 100 * n)]
      ring
    obtain ⟨Q, hQ, hQb⟩ := hfin (100 * n - 150) (100 * n) (p n) hGrowthBound (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (hPowBound8 _ _ (by omega))⟩

end ArithmeticResults
