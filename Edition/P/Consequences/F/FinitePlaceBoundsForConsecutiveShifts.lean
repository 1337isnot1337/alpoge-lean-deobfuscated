/- Reading edition
Bounds finite prime contributions for consecutive shifts by logarithmic heights, gaining
an extra log P for shifts divisible by a prime ideal squared above a prime at least P.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real NumberField IsDedekindDomain Module StatementData Height

private lemma abs_falling_coeff_le_factorial (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ (J.factorial : ℤ) := by
  induction J generalizing k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_mul, abs_neg]
      have h1 := ih 0
      have h2 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      rw [h2]
      nlinarith [abs_nonneg ((∏ i ∈ range J, (X - C (i : ℤ))).coeff 0),
        (Nat.cast_nonneg (J.factorial) : (0 : ℤ) ≤ J.factorial)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      calc |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k -
            (∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)|
          ≤ |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| +
            |(∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)| := abs_sub _ _
        _ ≤ (J.factorial : ℤ) + (J.factorial : ℤ) * J := by
          rw [abs_mul, h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg J))
        _ = ((J : ℤ) + 1) * J.factorial := by ring

private lemma abs_falling_coeff_le_self_pow (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ ((J ^ J : ℕ) : ℤ) :=
  (abs_falling_coeff_le_factorial J k).trans (by exact_mod_cast Nat.factorial_le_pow J)

variable {K : Type} [Field K] [NumberField K]

private def numeratorPrimeLog (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def denominatorPrimeLog (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma log_abs_norm_pos3 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma numerator_prime_log_nonneg (y : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ numeratorPrimeLog y v := by
  unfold numeratorPrimeLog
  split_ifs
  exacts [(log_abs_norm_pos3 v).le, le_rfl]

private lemma denominator_prime_log_nonneg (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ denominatorPrimeLog x v := by
  unfold denominatorPrimeLog
  split_ifs
  exacts [(log_abs_norm_pos3 v).le, le_rfl]

private lemma to_nnreal_exp_eq_zpow2 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma mul_log_norm_le_pos_log_of_exp_le (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [to_nnreal_exp_eq_zpow2, zpow_natCast] at hmono
  have hVal2 : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos hVal2
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma mul_log_norm_le_posLog_inv2 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply mul_log_norm_le_pos_log_of_exp_le
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma log_norm_le_pos_log_inv_of_valuation_lt_one (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := mul_log_norm_le_posLog_inv2 v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma log_norm_le_pos_log_of_one_lt_valuation (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := mul_log_norm_le_pos_log_of_exp_le v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma finite_support_pos_log_finite_place3 (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v hWitness ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hWitness ⊢
  intro h1
  exact hWitness (by rw [h1, Real.posLog_one])

private lemma finsum_pos_log_finite_place_le_log_height (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma numerator_prime_log_le_posLog_inv {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    numeratorPrimeLog y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold numeratorPrimeLog
  split_ifs with h
  · exact log_norm_le_pos_log_inv_of_valuation_lt_one v hy h
  · exact Real.posLog_nonneg

private lemma denominator_prime_log_le_posLog (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    denominatorPrimeLog x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold denominatorPrimeLog
  split_ifs with h
  · exact log_norm_le_pos_log_of_one_lt_valuation v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma support_subset_of_nonneg_of_le {f g : HeightOneSpectrum (𝓞 K) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g :=
  fun v hWitness ↦ ((lt_of_le_of_ne (hf v) (Ne.symm hWitness)).trans_le (h v)).ne'

private lemma finite_support_numerator_prime_log {y : K} (hy : y ≠ 0) :
    (Function.support (numeratorPrimeLog y)).Finite :=
  (finite_support_pos_log_finite_place3 y⁻¹).subset
    (support_subset_of_nonneg_of_le (numerator_prime_log_nonneg y) (numerator_prime_log_le_posLog_inv hy))

private lemma finite_support_denominator_prime_log (x : K) : (Function.support (denominatorPrimeLog x)).Finite :=
  (finite_support_pos_log_finite_place3 x).subset (support_subset_of_nonneg_of_le (denominator_prime_log_nonneg x) (denominator_prime_log_le_posLog x))

private lemma sum_numerator_prime_log_le_height {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, numeratorPrimeLog y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, numeratorPrimeLog y v
      ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (finite_support_numerator_prime_log hy) (finite_support_pos_log_finite_place3 y⁻¹)
          (numerator_prime_log_le_posLog_inv hy)
    _ ≤ logHeight₁ y⁻¹ := finsum_pos_log_finite_place_le_log_height y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma sum_denominator_prime_log_le_height (x : K) : ∑ᶠ v, denominatorPrimeLog x v ≤ logHeight₁ x :=
  (finsum_le_finsum (finite_support_denominator_prime_log x) (finite_support_pos_log_finite_place3 x)
    (denominator_prime_log_le_posLog x)).trans (finsum_pos_log_finite_place_le_log_height x)

private lemma numerator_sum_add_log_norm_le_height {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, numeratorPrimeLog y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set S := (finite_support_pos_log_finite_place3 y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have hWeightAux4 : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := mul_log_norm_le_posLog_inv2 w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have hwAux4 : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (log_abs_norm_pos3 w)).trans_le hWeightAux4).ne'
  have hzLeS : Function.support (numeratorPrimeLog y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact support_subset_of_nonneg_of_le (numerator_prime_log_nonneg y) (numerator_prime_log_le_posLog_inv hy)
  have hFix : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ hzLeS, ← Finset.add_sum_erase S _ hwAux4]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ hFix, ← logHeight₁_inv y]
    exact finsum_pos_log_finite_place_le_log_height y⁻¹
  rw [← Finset.add_sum_erase S _ hwAux4] at hsum
  have hRest : ∑ v ∈ S.erase w, numeratorPrimeLog y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ numerator_prime_log_le_posLog_inv hy v
  have hzw : numeratorPrimeLog y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [numeratorPrimeLog, hlt, ↓reduceIte]
  linarith

private lemma prime_le_absNorm_of_mem {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow hKNeZero p

private lemma log_height_one_nat_cast_le (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have slotDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, slotDegree] at h
    push_cast
    linarith

private lemma logHeight_sub_natCast_le (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have slotDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, slotDegree, ← sub_eq_add_neg] at h
  have hi := log_height_one_nat_cast_le (K := K) i
  linarith

private lemma local_shift_log_le_sum (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      denominatorPrimeLog x v + ∑ i ∈ range J, numeratorPrimeLog (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, numeratorPrimeLog (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ numerator_prime_log_nonneg _ v
  split_ifs with h
  · rcases h with h | h
    · have : denominatorPrimeLog x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [denominatorPrimeLog, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! hControl4
        exact (Finset.one_le_prod hControl4).not_gt h
      have h1 : numeratorPrimeLog (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [numeratorPrimeLog, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ numeratorPrimeLog (x - (j : K)) v)
        (fun j _ ↦ numerator_prime_log_nonneg (x - (j : K)) v) hi
      have h3 := denominator_prime_log_nonneg x v
      linarith
  · linarith [denominator_prime_log_nonneg x v]

private lemma shift_prime_log_sum_le (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, denominatorPrimeLog x v + ∑ i ∈ range J, ∑ᶠ v, numeratorPrimeLog (x - i) v := by
  have hNonzero : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ numeratorPrimeLog (x - i) v).Finite :=
    fun i hi ↦ finite_support_numerator_prime_log (hNonzero i hi)
  have hSupportFinite9 : (Function.support fun v ↦ ∑ i ∈ range J, numeratorPrimeLog (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v hWitness ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact hWitness (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      denominatorPrimeLog x v + ∑ i ∈ range J, numeratorPrimeLog (x - i) v).Finite :=
    ((finite_support_denominator_prime_log x).union hSupportFinite9).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ numeratorPrimeLog (x - i) v) hz,
    ← finsum_add_distrib (finite_support_denominator_prime_log x) hSupportFinite9]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (support_subset_of_nonneg_of_le (fun v ↦ ?_) (local_shift_log_le_sum x J)))
    hG (local_shift_log_le_sum x J)
  split_ifs
  exacts [(log_abs_norm_pos3 v).le, le_rfl]

private lemma shift_log_sum_add_log_threshold_le {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, numeratorPrimeLog (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have hNonzero : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, hAux3, hVal2⟩ := hw i hI
    have h1 := numerator_sum_add_log_norm_le_height hNonzero w hVal2
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast prime_le_absNorm_of_mem hp w hAux3))
    linarith
  · simpa using sum_numerator_prime_log_le_height hNonzero

theorem shift_height_bound_of_parametric_bound : ShiftValuationBoundFromIndex := by
  intro ConstParams hCK2 s J K _ _ hs x I P hJP hIJ hx hw
  set posDef2 : ℤ[X] := ∏ i ∈ range J, (X - C (i : ℤ)) with hQz
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have hMapEq12 : posDef2.map (Int.castRingHom ℚ) = Q := by
    simp [hQz, hQ, Polynomial.map_prod]
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have hdeg : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have hNatDegEq2 : posDef2.natDegree = J := by
    rw [← hdeg, ← hMapEq12, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hC₀ := hCK2 posDef2 (hMapEq12 ▸ hsep) (J ^ J) s 0 (abs_falling_coeff_le_self_pow J)
  rw [hMapEq12, hNatDegEq2] at hC₀
  set C₀ : ℝ := ((ConstParams J (J ^ J) s 0 : ℕ) : ℝ) with hCDef3
  suffices key : (#I : ℝ) * log P / s ≤
      3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + (C₀ + J * J * log 2) by
    have hlog : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hJLe : (J : ℝ) * J * log 2 ≤ J * J :=
      mul_le_of_le_one_right (by positivity) hlog
    unfold shiftIndexConstant
    push_cast
    linarith
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have hEvalNe17 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hSAux := hC₀ K hs x hEvalNe17
  simp only [hdeg, Nat.cast_zero, zero_add, div_one] at hSAux
  have hTruncEq := shift_prime_log_sum_le x J hx
  have hUpperEstimate := sum_denominator_prime_log_le_height x
  have hPointSet :
      ∑ i ∈ range J, (∑ᶠ v, numeratorPrimeLog (x - i) v + (if i ∈ I then log P else 0)) ≤
        ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      shift_log_sum_add_log_threshold_le (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at hPointSet
  have hHeightSumBound : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (logHeight_sub_natCast_le x i).trans ?_
    have hiNotMem : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hHeightSumBound
  unfold truncCount2 at hSAux
  unfold ht at hSAux ⊢
  rw [hQx, hs] at hSAux
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have hJLogNonneg : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with hIndexJ | hIndexJ
    · simp [hIndexJ]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast hIndexJ
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right hSAux hd.le
    have hFirstProduct : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have hSecondProduct : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have hDeltaLe4 : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg hJLogNonneg hd.le
  rw [hDeltaLe4]
  nlinarith

end ArithmeticResults.PolynomialSieveBounds
