/- Reading edition
Factors the conductor of a globally minimal integral Weierstrass curve over discriminant
primes and uses local exponent estimates to compare it with the weighted radical.
-/

module

public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private noncomputable def integralConductorExponent (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    importedConductorExponent ((W.baseChange ℚ).baseChange ℚ_[n])
  else 0

private theorem integral_conductor_exponent_at_prime (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    integralConductorExponent W p = importedConductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  simp [integralConductorExponent, hp.out]

private theorem conductor_exponent_bounds_at_bad_prime (hLocalFactor : MinimalModelConductorExponentBounds) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W) {p : ℕ} (hp : p ∈ W.Δ.natAbs.primeFactors) :
    (¬ (p : ℤ) ∣ W.c₄ → integralConductorExponent W p = 1) ∧
      ((p : ℤ) ∣ W.c₄ → 2 ≤ integralConductorExponent W p ∧ integralConductorExponent W p ≤ 2 + padicValNat p 1728) := by
  obtain ⟨hpr, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have h := hLocalFactor W p hΔ hW _ (integral_conductor_exponent_at_prime W)
  have hd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr hdvd
  exact ⟨h.2.1 hd, h.2.2 hd⟩

private theorem conductor_eq_discr_prime_product (hLocalFactor : MinimalModelConductorExponentBounds) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W) :
    importedConductor (W.baseChange ℚ) = ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ integralConductorExponent W p := by
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ integralConductorExponent W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine hp ?_
    dsimp only
    rw [(hLocalFactor W p hΔ hW _ (integral_conductor_exponent_at_prime W)).1 (mt Int.natCast_dvd.mp hdvd), pow_zero]
  have hfin : importedConductor (W.baseChange ℚ) = ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ integralConductorExponent W p :=
    finprod_congr fun p ↦ by simp [integralConductorExponent, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ integralConductorExponent W n),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp]

private theorem prod_prime_valuation_pow_dvd {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  rw [Finset.prod_congr rfl fun p hp ↦ by rw [← Nat.factorization_def n (hS p hp)]]
  calc ∏ p ∈ S, p ^ n.factorization p
      ∣ ∏ p ∈ S ∪ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

theorem conductor_radical_bounds_of_local : ConsequencesOfConductorBounds := by
  intro hLocalFactor
  refine ⟨fun W hΔ hW ↦ ?_, fun W hΔ hW ↦ ?_⟩
  · rw [conductor_eq_discr_prime_product hLocalFactor hΔ hW, curveWeightedRadical, weightedRadical]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_⟩
    have h := conductor_exponent_bounds_at_bad_prime hLocalFactor hΔ hW hp
    split_ifs with hc
    · exact pow_dvd_pow p (h.2 hc).1
    · rw [h.1 hc, pow_one]
  · rw [conductor_eq_discr_prime_product hLocalFactor hΔ hW, curveWeightedRadical, weightedRadical]
    calc ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ integralConductorExponent W p
        ∣ ∏ p ∈ W.Δ.natAbs.primeFactors,
            ((if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * p ^ padicValNat p 1728) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have h := conductor_exponent_bounds_at_bad_prime hLocalFactor hΔ hW hp
            split_ifs with hc
            · rw [← pow_add]
              exact pow_dvd_pow p (h.2 hc).2
            · rw [h.1 hc, pow_one]
              exact dvd_mul_right p _
      _ = (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) *
            ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ padicValNat p 1728 :=
          Finset.prod_mul_distrib
      _ ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
          rw [mul_comm]
          exact mul_dvd_mul_right (prod_prime_valuation_pow_dvd (by norm_num) _
            fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _

end ArithmeticResults
