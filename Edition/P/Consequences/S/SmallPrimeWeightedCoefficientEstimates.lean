/- Reading edition
Expresses coefficients at powers of two and three as weighted residue averages and derives
nonnegativity, geometric decay and positivity of the initial higher coefficient.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private lemma residue_average_const {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    residuePairAverage m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [residuePairAverage, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma residue_average_mono {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    residuePairAverage m φ ≤ residuePairAverage m ψ := by
  unfold residuePairAverage
  gcongr with a _ b _
  exact h _ _

private lemma residue_average_nonneg {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ residuePairAverage m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma residue_average_const_mul (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    residuePairAverage m (fun A B => c * φ A B) = c * residuePairAverage m φ := by
  simp only [residuePairAverage, ← Finset.mul_sum, mul_div_assoc]

private lemma indicator_nonneg2 (P : Prop) : 0 ≤ realIndicator P := by
  unfold realIndicator
  split_ifs <;> norm_num

private lemma prime_pow_coeff_eq_local_average (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    weightedResidueAverage f (p ^ e) = residuePairAverage (p ^ (6 * e)) fun A B =>
      (localSignedWeight p e A B : ℝ) * localDiscriminantScale f p e A B ^ ((5 : ℝ) / 6) := by
  have hCountEq (A B : ℤ) : signedWeight (p ^ e) A B = localSignedWeight p e A B := by
    rw [signedWeight, hp.factorization_pow, Finsupp.prod_single_index]
    simp [localSignedWeight]
  have hLocalScaleEq (A B : ℤ) : discriminantScale2 f (p ^ e) A B = localDiscriminantScale f p e A B := by
    rw [discriminantScale2, hp.factorization_pow, Finsupp.prod_single_index]
    simp [localDiscriminantScale]
  simp only [weightedResidueAverage, hCountEq, hLocalScaleEq]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma small_prime_weighted_sieve_formula (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hpLtFive : p < 5)
    (k : ℕ) (A B : ℤ) :
    (localSignedWeight p (k + 2) A B : ℝ) * localDiscriminantScale f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      realIndicator (discriminantForm A B ≠ 0 ∧ IsLocallyFourthSixthPrimitive p A B ∧ discriminantFactorValuation p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : IsLocalCorrectionPrime p A B := Or.inl hpLtFive
  have ht : largePrimeConductorExponent p A B = 0 := by simp [largePrimeConductorExponent, hpLtFive]
  have hLocalScaleEq : localDiscriminantScale f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [localDiscriminantScale, hpLtFive]
  rw [hLocalScaleEq, localSignedWeight, realIndicator, excessDiscriminantExponent, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem small_prime_coefficients_of_density : SmallPrimeBoundsFromDensity := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hpLtFive : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ realIndicator (discriminantForm A B ≠ 0 ∧ IsLocallyFourthSixthPrimitive p A B ∧
      discriminantFactorValuation p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (indicator_nonneg2 _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨residue_average_nonneg (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [prime_pow_coeff_eq_local_average f hprime]
    have h (A B : ℤ) : (localSignedWeight p 1 A B : ℝ) * localDiscriminantScale f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [localSignedWeight, localDiscriminantScale, IsLocalCorrectionPrime, hpLtFive]
    simp only [h]
    exact residue_average_const (pow_ne_zero _ hprime.ne_zero) _
  · rw [prime_pow_coeff_eq_local_average f hprime, smallPrimeValuationTerm]
    congr 1
    funext A B
    exact small_prime_weighted_sieve_formula f hpLtFive k A B
  · have hIndicatorEq (A B : ℤ) : realIndicator (discriminantForm A B ≠ 0 ∧ IsLocallyFourthSixthPrimitive p A B ∧
          discriminantFactorValuation p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          realIndicator (IsLocallyFourthSixthPrimitive p A B ∧ (p : ℤ) ^ k ∣ discriminantForm A B) := by
      unfold realIndicator
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have hPowSplit : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc smallPrimeValuationTerm f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * residuePairAverage (p ^ (6 * (k + 2))) fun A B =>
            realIndicator (IsLocallyFourthSixthPrimitive p A B ∧ (p : ℤ) ^ k ∣ discriminantForm A B) := by
          rw [← residue_average_const_mul]
          exact residue_average_mono hIndicatorEq
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [hPowSplit]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : discriminantForm 1 1 = 31 := by norm_num [discriminantForm]
    have hPrimOne : IsLocallyFourthSixthPrimitive p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [IsLocallyFourthSixthPrimitive]
    have hValZero : discriminantFactorValuation p 1 1 = 0 := by
      rw [discriminantFactorValuation, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : discriminantForm 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, realIndicator, hD, hPrimOne, hValZero, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end ArithmeticResults.ConductorCount2
