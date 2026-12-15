/- Reading edition
Combines local prime power sums in a monoid algebra to express a weighted divisor sum
using fourth-sixth primitivity and a discriminant quotient.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting MonoidAlgebra

private theorem sq_dvd_disc_form_of_not_primitive {p : ℕ} {A B : ℤ}
    (h : ¬ IsLocallyFourthSixthPrimitive p A B) : (p : ℤ) ^ 2 ∣ discriminantForm A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [IsLocallyFourthSixthPrimitive] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem local_condition_of_not_primitive {p : ℕ} {A B : ℤ} (h : ¬ IsLocallyFourthSixthPrimitive p A B) :
    IsLocalCorrectionPrime p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [IsLocallyFourthSixthPrimitive] using h
  exact Or.inr ⟨sq_dvd_disc_form_of_not_primitive h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def localWeightMonomial (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (localDiscriminantScale f p e A B) (localSignedWeight p e A B : ℝ)

private theorem local_weight_monomial_zero (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : localWeightMonomial f A B p 0 = 1 := by
  simp [localWeightMonomial, localDiscriminantScale, localSignedWeight, one_def]

private theorem prod_local_weight_monomials (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (localWeightMonomial f A B) = single (discriminantScale2 f n A B) (signedWeight n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (localDiscriminantScale f p e A B) (localSignedWeight p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [discriminantScale2, signedWeight, Finsupp.prod]

private noncomputable def evaluateWeights (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem evaluate_weights_single (φ : ℝ → ℝ) (v a : ℝ) :
    evaluateWeights φ (single v a) = a * φ v := by
  simp [evaluateWeights, coeff_single, Finsupp.linearCombination_single]

private theorem evaluate_weights_sum {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : evaluateWeights φ (∑ i ∈ s, x i) = ∑ i ∈ s, evaluateWeights φ (x i) := by
  simp [evaluateWeights, coeff_sum, map_sum]

private theorem local_power_dvd_scaled_disc_cube (hI : DiscriminantFactorizationIdentities) {A B : ℤ}
    (hD : discriminantForm A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : IsLocalCorrectionPrime p A B) :
    p ^ (excessDiscriminantExponent p A B + 2) ∣ 36 * (discriminantForm A B).natAbs ^ 3 := by
  obtain ⟨hIndexJ, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, hExcess⟩ := hloc p hp
  have hpi : p ^ excessDiscriminantExponent p A B ∣ (discriminantForm A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (discriminantToLargeConductorRatio A B) p).trans (Dvd.intro_left _ hIndexJ)
  rw [pow_add]
  by_cases h5 : p < 5
  · have hpSqDvd36 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul hpSqDvd36 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : excessDiscriminantExponent p A B ≠ 0 := by have := (hExcess (by omega)).mp hs; omega
    have hpDvdDisc3 : p ∣ (discriminantForm A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (discriminantForm A B).natAbs ^ 3 = (discriminantForm A B).natAbs * (discriminantForm A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd hpDvdDisc3 2)) 36

private theorem sum_local_weight_monomials (hI : DiscriminantFactorizationIdentities) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : discriminantForm A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (discriminantForm A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (discriminantForm A B).natAbs ^ 3).factorization p + 1),
        localWeightMonomial f A B p e =
      single ((p : ℝ) ^ excessDiscriminantExponent p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (realIndicator (IsLocallyFourthSixthPrimitive p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (discriminantForm A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, hvEq⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [hvEq, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : IsLocalCorrectionPrime p A B
  · have hlt : excessDiscriminantExponent p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (local_power_dvd_scaled_disc_cube hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [localWeightMonomial, localSignedWeight, Ne.symm he]]
    have h1 : localSignedWeight p 1 A B = -1 := by simp [localSignedWeight, hs]
    have h2 :
        (localSignedWeight p (excessDiscriminantExponent p A B + 2) A B : ℝ) = realIndicator (IsLocallyFourthSixthPrimitive p A B) := by
      unfold localSignedWeight realIndicator
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : IsLocallyFourthSixthPrimitive p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : localDiscriminantScale f p (excessDiscriminantExponent p A B + 1 + 1) A B =
        (p : ℝ) ^ excessDiscriminantExponent p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [localDiscriminantScale]
    have h4 : localDiscriminantScale f p 1 A B = 1 ∧ localDiscriminantScale f p 0 A B = 1 ∧ localSignedWeight p 0 A B = 1 := by
      simp [localDiscriminantScale, localSignedWeight]
    simp only [localWeightMonomial, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : excessDiscriminantExponent p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : IsLocallyFourthSixthPrimitive p A B := fun h ↦ hs (local_condition_of_not_primitive (not_not.mpr h))
    simp [localWeightMonomial, localSignedWeight, localDiscriminantScale, hs, h5, h0, hr, realIndicator]

private theorem prod_local_primitive_indicators {A B : ℤ} (hD : discriminantForm A B ≠ 0) :
    ∏ p ∈ (36 * (discriminantForm A B).natAbs ^ 3).primeFactors, realIndicator (IsLocallyFourthSixthPrimitive p A B) =
      realIndicator (IsMinimalPair A B) := by
  have hM : 36 * (discriminantForm A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : IsMinimalPair A B
  · rw [realIndicator, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [realIndicator,
        ite_eq_left (show IsLocallyFourthSixthPrimitive p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [realIndicator, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ IsLocallyFourthSixthPrimitive p A B := by
      simpa [IsMinimalPair, IsLocallyFourthSixthPrimitive] using h
    have hpDvdDisc3 : p ∣ (discriminantForm A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (sq_dvd_disc_form_of_not_primitive hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (hpDvdDisc3.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [realIndicator, ite_eq_right hnr]

private theorem prod_local_ratios_eq_disc_quotient (hI : DiscriminantFactorizationIdentities) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : discriminantForm A B ≠ 0) :
    ∏ p ∈ (36 * (discriminantForm A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ excessDiscriminantExponent p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|discriminantForm A B| : ℤ) : ℝ) / conductorWithLocalExponents f A B := by
  set M := 36 * (discriminantForm A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨hIndexJ, hloc⟩ := hI A B hD
  have hRatioNeZero : discriminantToLargeConductorRatio A B ≠ 0 := right_ne_zero_of_mul (hIndexJ.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have hCondNeZero : conductorAwayFromTwoThree A B ≠ 0 :=
    left_ne_zero_of_mul (hIndexJ.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have hRatioDvd : discriminantToLargeConductorRatio A B ∣ M :=
    ((Dvd.intro_left _ hIndexJ).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have hProdEq : ∏ p ∈ M.primeFactors, p ^ excessDiscriminantExponent p A B = discriminantToLargeConductorRatio A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hRatioNeZero]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono hRatioDvd hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have hProdReal : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have hProdEq19 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ excessDiscriminantExponent p A B = discriminantToLargeConductorRatio A B := by
    exact_mod_cast hProdEq
  rw [Finset.prod_div_distrib, hProdReal, hProdEq19, ← Int.natCast_natAbs, ← hIndexJ, conductorWithLocalExponents]
  push_cast
  field_simp

theorem weighted_divisor_sum_of_local_data : SieveIdentityFromFactorization := by
  intro hI hP f A B hD φ
  have hM : 36 * (discriminantForm A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (localWeightMonomial f A B) (local_weight_monomial_zero f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ sum_local_weight_monomials hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (discriminantForm A B).natAbs ^ 3).divisors,
        (signedWeight n A B : ℝ) * φ (discriminantScale2 f n A B)
      = evaluateWeights φ (∑ n ∈ (36 * (discriminantForm A B).natAbs ^ 3).divisors,
          n.factorization.prod (localWeightMonomial f A B)) := by
        simp only [evaluate_weights_sum, prod_local_weight_monomials, evaluate_weights_single]
    _ = _ := by
        rw [key, evaluate_weights_single, prod_local_primitive_indicators hD, prod_local_ratios_eq_disc_quotient hI f hD]

end ArithmeticResults.ConductorCount2
