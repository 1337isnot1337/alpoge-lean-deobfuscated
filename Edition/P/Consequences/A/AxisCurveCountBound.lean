/- Reading edition
Bounds the number of primitive curves with A = 0 or B = 0 and bounded conductor proxy by
counting power-bounded integers sharing a large-prime radical, using a 2^ω divisor
estimate.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private def largePrimeRadical (k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors with 5 ≤ p, p

private lemma primeFactors_largePrimeRadical (k : ℤ) :
    (largePrimeRadical k).primeFactors = {p ∈ k.natAbs.primeFactors | 5 ≤ p} :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma largePrimeRadical_pos (k : ℤ) : 0 < largePrimeRadical k :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma large_primeFactors_mul_pow {c m j : ℕ} (hc : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ c)
    (hc0 : c ≠ 0) (hj : j ≠ 0) :
    {p ∈ (c * m ^ j).primeFactors | 5 ≤ p} = {p ∈ m.primeFactors | 5 ≤ p} := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hd, hNonzero⟩, h5⟩
    refine ⟨⟨hp, ?_, ?_⟩, h5⟩
    · rcases hp.dvd_mul.mp hd with h | h
      · exact absurd h (hc p hp h5)
      · exact hp.dvd_of_dvd_pow h
    · rintro rfl
      simp [zero_pow hj] at hNonzero
  · rintro ⟨⟨hp, hd, hNonzero⟩, h5⟩
    exact ⟨⟨hp, dvd_mul_of_dvd_right (dvd_pow hd hj) _, mul_ne_zero hc0 (pow_ne_zero _ hNonzero)⟩, h5⟩

private lemma conductor_zero_right (A : ℤ) :
    conductorAwayFromTwoThree A 0 = largePrimeRadical A ^ 2 := by
  have h : (discriminantForm A 0).natAbs = 4 * A.natAbs ^ 3 := by
    simp [discriminantForm, Int.natAbs_mul, Int.natAbs_pow]
  have hc : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ 4 := fun p _ h5 hd => by
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [conductorAwayFromTwoThree, h, large_primeFactors_mul_pow hc (by norm_num) (by norm_num),
    largePrimeRadical, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp => by
    simp [Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]

private lemma conductor_zero_left (B : ℤ) :
    conductorAwayFromTwoThree 0 B = largePrimeRadical B ^ 2 := by
  have h : (discriminantForm 0 B).natAbs = 27 * B.natAbs ^ 2 := by
    simp [discriminantForm, Int.natAbs_mul, Int.natAbs_pow]
  have hc : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ 27 := fun p hp h5 hd => by
    have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact hd)
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  rw [conductorAwayFromTwoThree, h, large_primeFactors_mul_pow hc (by norm_num) (by norm_num),
    largePrimeRadical, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ => by simp

private lemma natAbs_dvd_radical_pow {k : ℤ} {e : ℕ} (hk : k ≠ 0)
    (hVanish : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ (e + 1) ∣ k) :
    k.natAbs ∣ (∏ p ∈ insert 2 (insert 3 (largePrimeRadical k).primeFactors), p) ^ e := by
  have hk' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have hle : ∀ p ∈ k.natAbs.primeFactors, k.natAbs.factorization p ≤ e := by
    intro p hp
    by_contra h
    apply hVanish p (Nat.prime_of_mem_primeFactors hp)
    have hd : p ^ (e + 1) ∣ k.natAbs := (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd _ _)
    exact_mod_cast Int.natCast_dvd.mpr hd
  have hsub : k.natAbs.primeFactors ⊆ insert 2 (insert 3 (largePrimeRadical k).primeFactors) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [primeFactors_largePrimeRadical]
    simp only [Finset.mem_insert, Finset.mem_filter]
    by_cases h5 : 5 ≤ p
    · exact Or.inr (Or.inr ⟨hp, h5⟩)
    · have := hpp.two_le
      interval_cases p <;> simp_all (config := {decide := true})
  calc k.natAbs = ∏ p ∈ k.natAbs.primeFactors, p ^ k.natAbs.factorization p :=
        Nat.prod_primeFactors_pow_factorization hk'
    _ ∣ ∏ p ∈ k.natAbs.primeFactors, p ^ e :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hle p hp)
    _ = (∏ p ∈ k.natAbs.primeFactors, p) ^ e := Finset.prod_pow _ _ _
    _ ∣ _ := pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hsub) e

private lemma card_divisors_prod_pow {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (e : ℕ) :
    ((∏ p ∈ Q, p) ^ e).divisors.card = (e + 1) ^ Q.card := by
  have h0 : ∏ p ∈ Q, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).ne_zero
  rcases eq_or_ne e 0 with rfl | he
  · simp
  rw [Nat.card_divisors (pow_ne_zero _ h0), Nat.primeFactors_pow _ he, Nat.primeFactors_prod hQ,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_pow, Nat.factorization_prod fun q hq => (hQ q hq).ne_zero,
    Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hQ q hq).factorization]]
  simp [Finsupp.single_apply, hp]

private lemma card_le_of_fixed_largeRadical {F : Finset ℤ} {e r : ℕ}
    (hF : ∀ k ∈ F, k ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ (e + 1) ∣ k) ∧
      largePrimeRadical k = r) :
    F.card ≤ 2 * (e + 1) ^ (r.primeFactors.card + 2) := by
  set Q := insert 2 (insert 3 r.primeFactors) with hQDef
  have hQ : ∀ p ∈ Q, p.Prime := by
    simp only [Q, Finset.mem_insert]
    rintro p (rfl | rfl | hp)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_of_mem_primeFactors hp
  set D := ((∏ p ∈ Q, p) ^ e).divisors
  have hsub : F ⊆ D.image (fun d : ℕ => (d : ℤ)) ∪ D.image (fun d : ℕ => -(d : ℤ)) := by
    intro k hk
    obtain ⟨hkReal, hVanish, hr⟩ := hF k hk
    have hdvd := natAbs_dvd_radical_pow hkReal hVanish
    rw [hr] at hdvd
    have hd : k.natAbs ∈ D :=
      Nat.mem_divisors.mpr ⟨hdvd, pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (hQ p hp).ne_zero)⟩
    rcases Int.natAbs_eq k with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hd, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hd, h.symm⟩)
  have hQCard : Q.card ≤ r.primeFactors.card + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  calc F.card ≤ D.card + D.card := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le))
    _ = 2 * (e + 1) ^ Q.card := by rw [card_divisors_prod_pow hQ]; ring
    _ ≤ 2 * (e + 1) ^ (r.primeFactors.card + 2) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hQCard)

private lemma divisor_count_le_rpow (hω : DistinctPrimePowerBound) (n : ℕ) {X : ℝ} {e r : ℕ} (he : e ≤ 7)
    (hr : 1 ≤ r) (hrX : (r : ℝ) ≤ X) :
    ((2 * (e + 1) ^ (r.primeFactors.card + 2) : ℕ) : ℝ) ≤
      2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 * X ^ (1 / ((n : ℝ) + 1)) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hAuxBound : ((e : ℝ) + 1) ^ r.primeFactors.card ≤ ((2 : ℝ) ^ r.primeFactors.card) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have heBound2 : (e : ℝ) ≤ 7 := by exact_mod_cast he
    exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) _
  have hOmega := hω (3 * n + 2) r hr
  have hExp : (1 / (((3 * n + 2 : ℕ) : ℝ) + 1)) * ((3 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  calc ((2 * (e + 1) ^ (r.primeFactors.card + 2) : ℕ) : ℝ)
      = 2 * ((e : ℝ) + 1) ^ 2 * ((e : ℝ) + 1) ^ r.primeFactors.card := by push_cast; ring
    _ ≤ 2 * ((e : ℝ) + 1) ^ 2 * ((primeFactorPowerConstant (3 * n + 2) : ℝ) *
          (r : ℝ) ^ (1 / (((3 * n + 2 : ℕ) : ℝ) + 1))) ^ 3 := by
        gcongr
        exact hAuxBound.trans (pow_le_pow_left₀ (by positivity) hOmega 3)
    _ = 2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
          (r : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
        rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_mul hr0, hExp]
        ring
    _ ≤ _ := by gcongr

private lemma card_powerfree_le_rpow (hω : DistinctPrimePowerBound) (n : ℕ) {X : ℝ} (hX : 1 ≤ X) {e : ℕ}
    (he : e ≤ 7) {T : Finset ℤ}
    (hT : ∀ k ∈ T, k ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ (e + 1) ∣ k) ∧
      ((largePrimeRadical k : ℕ) : ℝ) ^ 2 ≤ X) :
    (T.card : ℝ) ≤ 2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by
  have hXZero : 0 ≤ X := zero_le_one.trans hX
  have hSqrtLe13 : √X ≤ X := Real.sqrt_le_iff.mpr ⟨hXZero, by nlinarith⟩
  set t := Finset.Icc 1 ⌊√X⌋₊
  have hmaps : (T : Set ℤ).MapsTo largePrimeRadical t := by
    intro k hk
    refine Finset.mem_Icc.mpr ⟨largePrimeRadical_pos k, Nat.le_floor ?_⟩
    exact (Real.le_sqrt (Nat.cast_nonneg _) hXZero).mpr (hT k hk).2.2
  have hFiberSum : ∀ r ∈ t, (({k ∈ T | largePrimeRadical k = r}.card : ℕ) : ℝ) ≤
      2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 * X ^ (1 / ((n : ℝ) + 1)) := by
    intro r hr
    obtain ⟨hr1, hrX⟩ := Finset.mem_Icc.mp hr
    have hcard := card_le_of_fixed_largeRadical (F := {k ∈ T | largePrimeRadical k = r}) (e := e) fun k hk => by
      obtain ⟨hkLeT, hkBound⟩ := Finset.mem_filter.mp hk
      exact ⟨(hT k hkLeT).1, (hT k hkLeT).2.1, hkBound⟩
    refine (Nat.cast_le.mpr hcard).trans (divisor_count_le_rpow hω n he hr1 ?_)
    exact ((Nat.cast_le.mpr hrX).trans (Nat.floor_le (Real.sqrt_nonneg X))).trans hSqrtLe13
  have ht : (t.card : ℝ) ≤ √X := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg X)
  calc (T.card : ℝ) = ∑ r ∈ t, (({k ∈ T | largePrimeRadical k = r}.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _r ∈ t, 2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
          X ^ (1 / ((n : ℝ) + 1)) := Finset.sum_le_sum hFiberSum
    _ = t.card * (2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
          X ^ (1 / ((n : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ √X * (2 * ((e : ℝ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
          X ^ (1 / ((n : ℝ) + 1))) := by gcongr
    _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add (zero_lt_one.trans_le hX)]
        ring

theorem axis_curve_count_bound : ZeroCoefficientFromPrimePowerBound := by
  intro hω n X hX S hS
  set BoundedSubdatumReduction := S.filter (fun q => q.2 = 0)
  set ua_mem_univ := S.filter (fun q => q.1 = 0)
  have hsplit : S.card ≤ BoundedSubdatumReduction.card + ua_mem_univ.card := by
    refine (Finset.card_le_card fun q hq => ?_).trans (Finset.card_union_le BoundedSubdatumReduction ua_mem_univ)
    rcases (hS q hq).2.1 with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  have hB : (BoundedSubdatumReduction.card : ℝ) ≤ 2 * ((3 : ℕ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by
    rw [← Finset.card_image_of_injOn (f := Prod.fst) fun q hq q' hq' h =>
      Prod.ext h (((Finset.mem_filter.mp hq).2).trans (Finset.mem_filter.mp hq').2.symm)]
    refine card_powerfree_le_rpow hω n hX (by norm_num) fun k hk => ?_
    obtain ⟨⟨A, B⟩, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hq2, hB0⟩ := Finset.mem_filter.mp hq
    obtain ⟨hReductionBound, -, hD, hN⟩ := hS _ hq2
    simp only at hB0 hReductionBound hD hN ⊢
    subst hB0
    refine ⟨fun hA => hD (by simp [hA, discriminantForm]), fun p hp h => hReductionBound p hp ⟨h, dvd_zero _⟩, ?_⟩
    rw [conductor_zero_right] at hN
    exact_mod_cast hN
  have hA : (ua_mem_univ.card : ℝ) ≤ 2 * ((5 : ℕ) + 1) ^ 2 * (primeFactorPowerConstant (3 * n + 2) : ℝ) ^ 3 *
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by
    rw [← Finset.card_image_of_injOn (f := Prod.snd) fun q hq q' hq' h =>
      Prod.ext (((Finset.mem_filter.mp hq).2).trans (Finset.mem_filter.mp hq').2.symm) h]
    refine card_powerfree_le_rpow hω n hX (by norm_num) fun k hk => ?_
    obtain ⟨⟨A, B⟩, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hq2, hNonneg⟩ := Finset.mem_filter.mp hq
    obtain ⟨hReductionBound, -, hD, hN⟩ := hS _ hq2
    simp only at hNonneg hReductionBound hD hN ⊢
    subst hNonneg
    refine ⟨fun hB => hD (by simp [hB, discriminantForm]), fun p hp h => hReductionBound p hp ⟨dvd_zero _, h⟩, ?_⟩
    rw [conductor_zero_left] at hN
    exact_mod_cast hN
  calc (S.card : ℝ) ≤ BoundedSubdatumReduction.card + ua_mem_univ.card := by exact_mod_cast hsplit
    _ ≤ _ := add_le_add hB hA
    _ = zeroCoefficientCountConstant n * X ^ ((1 : ℝ) / 2 + 1 / ((n           : ℝ) + 1)) := by
        simp only [zeroCoefficientCountConstant]
        push_cast
        ring

end ArithmeticResults.DiscriminantCounting
