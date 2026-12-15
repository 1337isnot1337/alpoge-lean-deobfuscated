/- Reading edition
Bounds prime-power valuations of number field discriminants by degree, deduces
discriminant bounds from prime support, shows unramified primes stay coprime to the
discriminant, and bounds log discriminants with a computable tower constant.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.E.ExtendedProjectImportCollection

namespace FieldOfDefinitionBounds

open NumberField Module Real AbelianVarietyGalois IntermediateField Finset AbelianVarietyArithmetic.ArithmeticAuxiliaries

theorem prime_pow_discr_factorization_le {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) : p ^ (discr k).natAbs.factorization p ≤ p ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra k AlgNumbers := (IsAlgClosed.lift : k →ₐ[ℚ] AlgNumbers).toRingHom.toAlgebra
  have : IsScalarTower ℚ k AlgNumbers := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k AlgNumbers
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k AlgNumbers
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (finrank_normal_closure_le_self_pow k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := discr_lower_bound_of_separation (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    galois_embedding_separation
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := norm_nat_mul_prime_part_eq_one (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have hPowLe : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (hPowLe.trans ?_)
  norm_cast
  rw [pow_mul p, pow_succ p]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right p (h1.trans (Nat.lt_pow_self hp.out.one_lt).le)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hp.out.pos _) hp.out.pos) (by gcongr))

theorem discr_le_of_prime_support {k : Type} [Field k] [NumberField k] {n Q : ℕ} (hn : finrank ℚ k ≤ n) (hQ : Q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr k).natAbs → p ∣ Q) :
    (discr k).natAbs ≤ Q ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (prod_le_prod fun p hp => prime_pow_discr_factorization_le
    (hp := ⟨Nat.prime_of_mem_primeFactors hp⟩) hn).trans ?_
  rw [prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hQ.bot_lt (prod_primes_dvd Q
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))) _

variable {K L : ComplexSubfield} [NumberField K] [NumberField L]

theorem not_dvd_discr_of_unramified2 {p : ℕ} [Fact p.Prime] (hK : ¬ p ∣ (discr K).natAbs)
    (h : ∀ w : FinitePlace6 K, placeDividesInt w p → ∀ g, isInertiaAt w g → ∀ z ∈ L, g.1 z = z) : ¬ p ∣ (discr L).natAbs := fun hd => by
  have hu : AbelianVarietyArithmetic.InertiaFixesTorsion L p := fun ι z hz => by
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic L AlgNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let e : AlgNumbers →ₐ[L] PadicAlgCl p := IsAlgClosed.lift
    have he : e.toRingHom z = ι z := e.commutes z
    let j := e.toRingHom.comp (algebraMap K AlgNumbers)
    obtain ⟨y, hy⟩ := norm_descent_of_galois_fixed K p e.toRingHom z fun g hg => h (embeddingPrime j)
      (by simpa [placeDividesInt] using (nat_cast_mem_embedding_prime_iff j).2 dvd_rfl) g ⟨⟨p, e.toRingHom, fun _ => Iff.rfl⟩, hg⟩ z z.2
    rw [he] at hy
    rw [hy]
    refine unramified_bound_of_not_dvd_discr (mt Int.natCast_dvd.1 hK) j y ?_
    rintro rfl
    exact hz (by simpa using hy)
  have h2 := discr_lower_bound_of_separation le_rfl (unit_separation_of_unramified hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_cast_lt_one_iff_dvd.2 hd) (not_lt.2 h2)

def selfPowerBound (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

theorem computable_selfPowerBound : Computable selfPowerBound := by
  have h : Primrec fun n : ℕ => n ^ n := primrec_nat_pow.comp .id .id
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp h)
    (Primrec.nat_mul.comp (.const 2) (primrec_nat_pow.comp h (.const 2)))) .id) (Primrec.succ.comp h)).to_comp

theorem log_discr_le_towerConst {n : ℕ} (hn : finrank ℚ L ≤ n) (S : Finset (FinitePlace6 K))
    (h : ∀ w ∉ S, ¬ placeDividesInt w n.factorial → ∀ g, isInertiaAt w g → ∀ z ∈ L, g.1 z = z) :
    log |(discr L : ℝ)| ≤ selfPowerBound n * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1) := by
  have hNormNe (w : FinitePlace6 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hS := prod_ne_zero_iff.2 fun w (_ : w ∈ S) => hNormNe w
  have hD := Int.natAbs_ne_zero.2 (discr_ne_zero K)
  have hF := n.factorial_ne_zero
  have habs (a : ℤ) : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hf : log n.factorial ≤ (n ^ n : ℕ) := (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 n.factorial_le_pow)
  have key {c x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : c ≤ a) :
      c * (log n.factorial + x) ≤ (a * (n ^ n + 1) : ℕ) * (x + 1) := by
    rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
    exact mul_le_mul ha (by nlinarith [mul_nonneg (n ^ n).cast_nonneg hx]) (by positivity) a.cast_nonneg
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hNormNe w), ← Nat.cast_prod, habs, habs]
  have := discr_le_of_prime_support hn (mul_ne_zero hF (mul_ne_zero hS hD)) fun p hp hd => by
    have := Fact.mk hp
    by_contra hc
    simp only [hp.dvd_mul, not_or] at hc
    have hw {w : FinitePlace6 K} {a : ℕ} (hp' : placeDividesInt w p) (ha : placeDividesInt w a) : p ∣ a := by_contra fun hx => by
      obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hx)).map (Int.castRingHom (𝓞 K))
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (e ▸ add_mem (Ideal.mul_mem_left _ _ hp') (Ideal.mul_mem_left _ _ ha)))
    exact not_dvd_discr_of_unramified2 hc.2.2 (fun w hp' => h w (fun hm => hc.2.1 ((hw hp'
      (by simpa [placeDividesInt] using Ideal.absNorm_mem w.asIdeal)).trans (dvd_prod_of_mem _ hm))) (mt (hw hp') hc.1)) hd
  refine (log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero L))) (Nat.cast_le.2 this)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_mul n.factorial, log_mul (by positivity) (by positivity),
    Nat.cast_mul (∏ w ∈ S, _), log_mul (by positivity) (by positivity)]
  exact key (by positivity) (Nat.cast_nonneg _) (Nat.cast_le.2 le_self_add)

end FieldOfDefinitionBounds
