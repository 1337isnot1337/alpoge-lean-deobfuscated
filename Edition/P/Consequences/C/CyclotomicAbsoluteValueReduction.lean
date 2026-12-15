/- Reading edition
Combines the identity |p| = |1 − ζ|ᵖ⁻¹ for primitive prime-order roots with finite-place
order bounds to derive a conditional valuation result.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Module Polynomial

private lemma abs_root_of_unity_eq_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {μ : K}
    {n : ℕ} (hn : n ≠ 0) (h : μ ^ n = 1) : v μ = 1 := by
  have hValMuPow : v μ ^ n = 1 := by rw [← v.map_pow, h, v.map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg μ) hn).mp hValMuPow

private lemma abs_one_sub_pow_le {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {μ : K} (hμ : v μ = 1) (k : ℕ) : v (1 - μ ^ k) ≤ v (1 - μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 1 - μ ^ (k + 1) = (1 - μ ^ k) + μ ^ k * (1 - μ) := by ring
    rw [hsplit]
    refine (hWitness _ _).trans (max_le ih ?_)
    rw [v.map_mul, v.map_pow, hμ, one_pow, one_mul]

private lemma abs_one_sub_primitive_root_eq {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {p : ℕ} (hp0 : p ≠ 0) {ζ μ : K} (hζ : IsPrimitiveRoot ζ p)
    (hμ : IsPrimitiveRoot μ p) : v (1 - μ) = v (1 - ζ) := by
  have : NeZero p := ⟨hp0⟩
  have h1 : v ζ = 1 := abs_root_of_unity_eq_one v hp0 hζ.pow_eq_one
  have h2 : v μ = 1 := abs_root_of_unity_eq_one v hp0 hμ.pow_eq_one
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  apply le_antisymm
  · rw [← hi]
    exact abs_one_sub_pow_le hWitness h1 i
  · rw [← hj]
    exact abs_one_sub_pow_le hWitness h2 j

private lemma abs_prime_eq_one_sub_root_pow {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    v (p : K) = v (1 - ζ) ^ (p - 1) := by
  have := Fact.mk hp
  have hPrimeProduct : (p : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    rw [← eval_one_cyclotomic_prime (R := K) (p := p), cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
      eval_prod]
    simp
  rw [hPrimeProduct, map_prod, Finset.prod_congr rfl fun μ hμ =>
      abs_one_sub_primitive_root_eq hWitness hp.ne_zero hζ ((mem_primitiveRoots hp.pos).mp hμ),
    Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime hp]

private lemma one_lt_absNorm4 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
  omega

private lemma one_le_order_of_valuation_lt_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {x : F} (hx : x ≠ 0) (h : w.valuation F x < 1) : 1 ≤ projectiveVanishingOrder w x := by
  have hx0 : w.valuation F x ≠ 0 := by simpa using hx
  have hLogValBound := (WithZero.log_lt_log hx0 one_ne_zero).mpr h
  rw [WithZero.log_one] at hLogValBound
  simp only [projectiveVanishingOrder]
  omega

private lemma order_prime_le_finrank {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) : projectiveVanishingOrder w (p : F) ≤ finrank ℚ F := by
  have hValPEqIntVal : w.valuation F (p : F) = w.intValuation (p : 𝓞 F) := by
    rw [← w.valuation_of_algebraMap (K := F)]
    simp
  have hx0 : w.valuation F (p : F) ≠ 0 := by simpa using hp.ne_zero
  have hx1 : w.valuation F (p : F) ≤ 1 := hValPEqIntVal ▸ w.intValuation_le_one _
  have hLogValBound := (WithZero.log_le_log hx0 one_ne_zero).mpr hx1
  rw [WithZero.log_one] at hLogValBound
  obtain ⟨k, hk⟩ : ∃ k : ℕ, projectiveVanishingOrder w (p : F) = k :=
    ⟨(projectiveVanishingOrder w (p : F)).toNat, (Int.toNat_of_nonneg (by simp only [projectiveVanishingOrder]; omega)).symm⟩
  have hxk : w.valuation F (p : F) = WithZero.exp (-(k : ℤ)) := by
    rw [← hk]
    simp only [projectiveVanishingOrder, neg_neg, WithZero.exp_log hx0]
  have hdvd : w.asIdeal ^ k ∣ Ideal.span {(p : 𝓞 F)} :=
    (w.intValuation_le_pow_iff_dvd _ k).mp (hValPEqIntVal ▸ hxk.le)
  have hnorm : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ finrank ℚ F := by
    rw [show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have hN : Ideal.absNorm w.asIdeal ^ k ∣ p ^ finrank ℚ F := by
    have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_pow, Ideal.absNorm_span_singleton, hnorm, Int.natAbs_pow, Int.natAbs_natCast] at h
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · rw [hk]
    simp
  have hN1 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ hkPos.ne').trans hN
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hN1
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · have := one_lt_absNorm4 w
      rw [hf, pow_zero] at this
      omega
    · exact hf
  rw [hf, ← pow_mul] at hN
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hN
  rw [hk]
  have : k ≤ f * k := Nat.le_mul_of_pos_left k hf1
  exact_mod_cast this.trans hle

theorem cyclotomic_valuation_reduction : CyclotomicBoundFromOrbitNorm := by
  intro hValPEqIntVal F _ _ K w v D p ζ hp hK hw hValD hζ
  obtain ⟨s, c, e, hs, he1, hNormProd, hc⟩ := hValPEqIntVal F K w v D hK hValD (1 - ζ)
  obtain ⟨hna, -, hF, -, -⟩ := hValD
  have hζ1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hr0 : 0 < v (1 - ζ) := v.pos (sub_ne_zero.mpr (Ne.symm hζ1))
  have hFixedImage : {y | ∃ σ, isInertiaFixing K v σ ∧ σ ζ = y} =
      (fun z => 1 - z) '' (s : Set (AlgebraicClosure F)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hs]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ (1 - ζ), ⟨σ, hσ, rfl⟩, by simp⟩
    · rintro ⟨z, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, by simp⟩
  have hcard : {y | ∃ σ, isInertiaFixing K v σ ∧ σ ζ = y}.ncard = s.card := by
    rw [hFixedImage, Set.ncard_image_of_injective _ sub_right_injective, Set.ncard_coe_finset]
  have hValProdPow : v (∏ y ∈ s, y) = v (1 - ζ) ^ s.card := by
    rw [map_prod, Finset.prod_congr rfl fun y hy => ?_, Finset.prod_const]
    obtain ⟨σ, -, rfl⟩ := (hs y).mp hy
    rw [map_sub, map_one]
    exact abs_one_sub_primitive_root_eq hna hp.ne_zero hζ (hζ.map_of_injective σ.injective)
  have hInertiaOne : isInertiaFixing K v 1 :=
    ⟨K.fixingSubgroup.one_mem, fun x _ => by simp⟩
  have hs1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨1 - ζ, (hs _).mpr ⟨1, hInertiaOne, rfl⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : v (1 - ζ) ^ (s.card * e) = 0 := by rw [pow_mul, ← hValProdPow, hc, map_zero, map_zero]
    exact (pow_pos hr0 _).ne' h0
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvp : v (algebraMap F _ (p : F)) = v (1 - ζ) ^ (p - 1) := by
    rw [map_natCast]
    exact abs_prime_eq_one_sub_root_pow hna hp hζ
  have hN1 : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast one_lt_absNorm4 w
  have key : (Ideal.absNorm w.asIdeal : ℝ) ^ (-projectiveVanishingOrder w (p : F) * ((s.card * e : ℕ) : ℤ)) =
      (Ideal.absNorm w.asIdeal : ℝ) ^ (-projectiveVanishingOrder w c * ((p - 1 : ℕ) : ℤ)) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← hF _ hp0, ← hF _ hc0, hvp, ← hc, hValProdPow,
      ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [zpow_right_inj₀ (by linarith) hN1.ne'] at key
  push_cast at key
  have hValP := one_le_order_of_valuation_lt_one w hp0 hw
  have han := order_prime_le_finrank w hp
  have hP : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
  have hCardOneLe : (1 : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast hs1
  have hEOneLe : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he1
  have heLeRankInt : (e : ℤ) ≤ (finrank F K : ℤ) := by exact_mod_cast hNormProd
  have hProductOneLe : (1 : ℤ) ≤ (s.card : ℤ) * e := by nlinarith
  have hb : 1 ≤ projectiveVanishingOrder w c := by
    by_contra hb
    have hOrderCNonpos : projectiveVanishingOrder w c ≤ 0 := by omega
    nlinarith
  have h1 : ((p - 1 : ℕ) : ℤ) ≤ projectiveVanishingOrder w c * ((p - 1 : ℕ) : ℤ) := by nlinarith
  have h2 : projectiveVanishingOrder w (p : F) * ((s.card : ℤ) * e) ≤ (finrank ℚ F : ℤ) * ((s.card : ℤ) * e) :=
    mul_le_mul_of_nonneg_right han (by positivity)
  have h3 : (s.card : ℤ) * e ≤ (s.card : ℤ) * (finrank F K : ℤ) :=
    mul_le_mul_of_nonneg_left heLeRankInt (by positivity)
  rw [hcard]
  have : ((p - 1 : ℕ) : ℤ) ≤ (finrank F K : ℤ) * (finrank ℚ F : ℤ) * (s.card : ℤ) := by
    nlinarith
  exact_mod_cast this

end ArithmeticResults
