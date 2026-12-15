/- Reading edition
Bounds the log of denominators by height and controls p-adic norms away from denominator
primes, then assembles exceptional prime set bounds for number fields.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.D.DecidingInertiaFixityByDiscriminants

namespace PeriodLatticeRealization.ConcreteEstimates

open AbelianVarietyGalois NumberField Height IsDedekindDomain Module AbelianVarietyArithmetic.ArithmeticAuxiliaries

open private exists_moved_basis_norm_ge_one from P.Periods.D.DecidingInertiaFixityByDiscriminants

namespace BadPrimesBounded

theorem sum_log_primeFactors_le_log {n : ℕ} (hn : n ≠ 0) : ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  refine Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

variable {L : Type} [Field L] [NumberField L]

theorem nat_denominator_ne_zero (x : L) : Algebra.natDenominator x ≠ 0 :=
  IsAlgebraic.natDenominator_ne_zero ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic x))

theorem log_natDenominator_le_logHeight (x : L) : Real.log (Algebra.natDenominator x) ≤ logHeight₁ x :=
  Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (nat_denominator_ne_zero x)) (natDenominator_le_mulHeight₁ x)

omit [NumberField L] in
theorem norm_le_one2 {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) {x : L}
    (h : ¬ p ∣ Algebra.natDenominator x) : ‖f x‖ ≤ 1 := by
  have i := norm_le_one_of_integral ((Algebra.isIntegral_natDenominator_smul x).map f.toIntAlgHom)
  change ‖f (Algebra.natDenominator x • x)‖ ≤ 1 at i
  rw [nsmul_eq_mul, map_mul, map_natCast, norm_mul] at i
  have one : ‖(Algebra.natDenominator x : PadicAlgCl p)‖ = 1 :=
    le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) (not_lt.1 (mt norm_nat_cast_lt_one_iff_dvd.1 h))
  rwa [one, one_mul] at i

omit [NumberField L] in
theorem norm_eq_one_of_not_dvd_denominators {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) {x : L} (hx : x ≠ 0)
    (h : ¬ p ∣ Algebra.natDenominator x) (h' : ¬ p ∣ Algebra.natDenominator x⁻¹) : ‖f x‖ = 1 := by
  have up := norm_le_one2 f h'
  rw [map_inv₀, norm_inv] at up
  exact le_antisymm (norm_le_one2 f h) ((inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero f).2 hx))).1 up)

theorem exists_exceptional_primes_of_height (ι : Type) [Fintype ι] (y : ι → L) : ∃ S : Finset ℕ,
    ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → HasEqualNonzeroNorms f y := by
  by_cases h₀ : ∀ b, y b = 0
  · refine ⟨∅, ?_, fun p _ f _ b b' hb => absurd (h₀ b) hb⟩
    simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι) (logHeight_nonneg y)
  push Not at h₀
  obtain ⟨b₀, hb₀⟩ := h₀
  set r : ι → L := fun b => y b / y b₀ with hr
  set n : ℕ := ∏ b, Algebra.natDenominator (r b) * Algebra.natDenominator (r b)⁻¹ with hnDef
  have ne (b : ι) : Algebra.natDenominator (r b) * Algebra.natDenominator (r b)⁻¹ ≠ 0 :=
    mul_ne_zero (nat_denominator_ne_zero _) (nat_denominator_ne_zero _)
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => ne b
  refine ⟨n.primeFactors, (sum_log_primeFactors_le_log hn).trans ?_, fun p _ f hp b b' hb hb' => ?_⟩
  · have hLogDenBound (b : ι) :
        Real.log (Algebra.natDenominator (r b) * Algebra.natDenominator (r b)⁻¹ : ℕ) ≤ 2 * logHeight y := by
      have hy : logHeight₁ (r b) ≤ logHeight y := by
        rw [hr, logHeight₁_div_eq_logHeight]
        convert logHeight_comp_le ![b, b₀] y using 2
        ext i
        fin_cases i <;> rfl
      have d := log_natDenominator_le_logHeight (r b)
      have d' := log_natDenominator_le_logHeight (r b)⁻¹
      rw [logHeight₁_inv] at d'
      push_cast
      rw [Real.log_mul (by exact_mod_cast nat_denominator_ne_zero _) (by exact_mod_cast nat_denominator_ne_zero _)]
      linarith
    calc Real.log n = ∑ b, Real.log (Algebra.natDenominator (r b) * Algebra.natDenominator (r b)⁻¹ : ℕ) := by
          rw [hnDef, Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast ne b]
      _ ≤ ∑ _b : ι, 2 * logHeight y := Finset.sum_le_sum fun b _ => hLogDenBound b
      _ = 2 * Fintype.card ι * logHeight y := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · have hpn : ¬ p ∣ n := fun d => hp (Nat.mem_primeFactors.2 ⟨Fact.out, d, hn⟩)
    have unit (c : ι) (hc : y c ≠ 0) : ‖f (r c)‖ = 1 := by
      have hDenDvd : Algebra.natDenominator (r c) * Algebra.natDenominator (r c)⁻¹ ∣ n :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
      exact norm_eq_one_of_not_dvd_denominators f (div_ne_zero hc hb₀) (fun d => hpn ((d.trans (dvd_mul_right _ _)).trans hDenDvd))
        (fun d => hpn ((d.trans (dvd_mul_left _ _)).trans hDenDvd))
    have eq (c : ι) : y c = r c * y b₀ := (div_mul_cancel₀ _ hb₀).symm
    rw [eq b, eq b', map_mul, map_mul, norm_mul, norm_mul, unit b hb, unit b' hb']

theorem exists_exceptional_primes_of_discr : ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* AlgNumbers) (ι : AlgNumbers →+* PadicAlgCl p) (γ : RingAut AlgNumbers), p ∉ S →
      ActsByResiduePower ι 1 γ → ∀ z, γ (f z) = f z := by
  have hd : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine ⟨(discr L).natAbs.primeFactors, (sum_log_primeFactors_le_log hd).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs]),
    fun p _ f ι γ hp fr z => by_contra fun ne => ?_⟩
  let K : ComplexSubfield := f.toRatAlgHom.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField f.toRatAlgHom
  have : FiniteDimensional ℚ K := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : NumberField K := {}
  have h : ¬ (p : ℤ) ∣ discr K := by
    rw [← discr_eq_discr_of_algEquiv L e]
    exact fun d => hp (Nat.mem_primeFactors.2 ⟨Fact.out, Int.natCast_dvd.1 d, hd⟩)
  obtain ⟨i, hi⟩ := exists_moved_basis_norm_ge_one h ι (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩ : f z ∈ K) ne
  exact hi.not_gt (by simpa using fr _ (hStepLe3 (ι.comp (algebraMap K AlgNumbers)) _))

theorem exists_ideals_above_primes (S : Finset ℕ) : ∃ T : Finset (HeightOneSpectrum (𝓞 L)),
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ L * ∑ p ∈ S, Real.log p ∧
      ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal := by
  classical
  set m : ℕ := ∏ p ∈ S.filter Nat.Prime, p with hValMul
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (Finset.mem_filter.1 hp).2.ne_zero
  have hI : Ideal.span {(m : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm
  set T := (Ideal.finite_factors hI).toFinset with hT
  refine ⟨T, ?_, fun w hw p hp pp mem => hw ?_⟩
  · have dvd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(m : 𝓞 L)} :=
      Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
        (v.isMaximal.coprime_of_ne w.isMaximal (mt HeightOneSpectrum.ext ne)))
        (fun w hw => by have := (Ideal.finite_factors hI).mem_toFinset.1 hw; exact this)
    have norm : Ideal.absNorm (Ideal.span {(m : 𝓞 L)}) = m ^ finrank ℚ L := by
      rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
        RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
    have le : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ m ^ finrank ℚ L := by
      rw [← map_prod, ← norm]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by rw [norm]; exact pow_ne_zero _ hm))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd dvd))
    have pos (w : HeightOneSpectrum (𝓞 L)) : (0 : ℝ) < Ideal.absNorm w.asIdeal := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
    calc ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal)
        = Real.log (∏ w ∈ T, Ideal.absNorm w.asIdeal : ℕ) := by
          rw [Nat.cast_prod, Real.log_prod fun w _ => (pos w).ne']
      _ ≤ Real.log (m ^ finrank ℚ L : ℕ) :=
          Real.log_le_log (by exact_mod_cast Finset.prod_pos fun w _ => by exact_mod_cast pos w) (by exact_mod_cast le)
      _ = finrank ℚ L * ∑ p ∈ S.filter Nat.Prime, Real.log p := by
          rw [Nat.cast_pow, Real.log_pow, hValMul, Nat.cast_prod,
            Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero]
      _ ≤ finrank ℚ L * ∑ p ∈ S, Real.log p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  · refine (Ideal.finite_factors hI).mem_toFinset.2 (show w.asIdeal ∣ _ from Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_))
    have pm : p ∣ m := Finset.dvd_prod_of_mem (fun q : ℕ => q) (Finset.mem_filter.2 ⟨hp, pp⟩)
    have : (p : 𝓞 L) ∣ (m : 𝓞 L) := Nat.cast_dvd_cast pm
    exact Ideal.mem_of_dvd _ this mem

end BadPrimesBounded

theorem prime_chart_exceptional_point_bound : BadPrimesBounded := fun L _ _ =>
  ⟨fun ι _ y => BadPrimesBounded.exists_exceptional_primes_of_height ι y, BadPrimesBounded.exists_exceptional_primes_of_discr (L := L), BadPrimesBounded.exists_ideals_above_primes⟩

end PeriodLatticeRealization.ConcreteEstimates
