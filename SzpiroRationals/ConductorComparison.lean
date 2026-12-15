import SzpiroRationals.ExponentBounds

/-!
# From conductor exponents to the conductor comparison

Reading edition of project 10, `P.M93117`. `conductorComparison_of_exponentBounds` proves
`ExponentBoundsImplyConductorComparison`: under `MinimalModelConductorExponentBounds`, every
globally minimal integral `W` with `Δ ≠ 0` has conductor `N` with `1 ≤ N`,
`curveWeightedRadical W ∣ N` and `N ∣ 1728 * curveWeightedRadical W`.

The exponent bounds give `f_p = 0` for `p ∤ Δ`, so `N` is the finite product of `p ^ f_p` over
the primes dividing `Δ`. Each factor is positive. The weighted radical is the product over the
same primes of `p ^ 2` if `p ∣ c₄` and `p` otherwise. Since `f_p = 1` when `p ∤ c₄` and
`2 ≤ f_p` when `p ∣ c₄`, it divides `N` factor by factor. Conversely, `f_p ≤ 2 + v_p(1728)`
when `p ∣ c₄`, so `p ^ f_p` divides the corresponding factor of the weighted radical times
`p ^ v_p(1728)`, and the product of these powers divides `1728`.

`conductorComparison_of_tateData` composes the two steps with the three local facts as
hypotheses.

The private declarations of the source are public here so that the checker can compare their
types.
-/

namespace SzpiroRationals

open WeierstrassCurve

-- Project 10 · P.M93117 · lines 11–15
/-- The conductor exponent of the rational curve `W` at `n` if `n` is prime, and `0`
otherwise. -/
noncomputable def integralConductorExponent (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    conductorExponent ((W.baseChange ℚ).baseChange ℚ_[n])
  else 0

-- Project 10 · P.M93117 · lines 17–19
/-- At a prime, `integralConductorExponent` is the conductor exponent. -/
theorem integralConductorExponent_of_prime (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    integralConductorExponent W p = conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  simp [integralConductorExponent, hp.out]

-- Project 10 · P.M93117 · lines 21–29
/-- Under the exponent bounds, for a globally minimal integral `W` with `Δ ≠ 0`, at a prime
dividing `Δ` the exponent is `1` if `p ∤ c₄` and lies between `2` and `2 + v_p(1728)` if
`p ∣ c₄`. -/
theorem integralConductorExponent_bounds (hbounds : MinimalModelConductorExponentBounds)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) {p : ℕ}
    (hp : p ∈ W.Δ.natAbs.primeFactors) :
    (¬ (p : ℤ) ∣ W.c₄ → integralConductorExponent W p = 1) ∧
      ((p : ℤ) ∣ W.c₄ → 2 ≤ integralConductorExponent W p ∧
        integralConductorExponent W p ≤ 2 + padicValNat p 1728) := by
  obtain ⟨hpr, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have h := hbounds W p hΔ hW _ (integralConductorExponent_of_prime W)
  have hd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr hdvd
  exact ⟨h.2.1 hd, h.2.2 hd⟩

-- Project 10 · P.M93117 · lines 31–48
/-- Under the exponent bounds, for a globally minimal integral `W` with `Δ ≠ 0`, the conductor
is the finite product of `p ^ f_p` over the primes dividing `Δ`. -/
theorem conductor_eq_prod_primeFactors (hbounds : MinimalModelConductorExponentBounds)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    conductor (W.baseChange ℚ) =
      ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ integralConductorExponent W p := by
  have hsupp : Function.mulSupport
      (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ integralConductorExponent W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine hp ?_
    dsimp only
    rw [(hbounds W p hΔ hW _ (integralConductorExponent_of_prime W)).1
      (mt Int.natCast_dvd.mp hdvd), pow_zero]
  have hfin : conductor (W.baseChange ℚ) =
      ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ integralConductorExponent W p :=
    finprod_congr fun p ↦ by simp [integralConductorExponent, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ integralConductorExponent W n),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp]

-- Project 10 · P.M93117 · lines 50–59
/-- For a finite set `S` of primes, `∏ p ∈ S, p ^ v_p(n)` divides `n ≠ 0`. -/
theorem prod_pow_padicValNat_dvd {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  rw [Finset.prod_congr rfl fun p hp ↦ by rw [← Nat.factorization_def n (hS p hp)]]
  calc ∏ p ∈ S, p ^ n.factorization p
      ∣ ∏ p ∈ S ∪ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

-- Project 10 · P.M93117 · lines 61–89
/-- The second step of the comparison: `MinimalModelConductorExponentBounds` implies
`WeightedRadicalDividesConductor` and `ConductorDividesWeightedRadical`. -/
theorem conductorComparison_of_exponentBounds : ExponentBoundsImplyConductorComparison := by
  intro hbounds
  refine ⟨fun W hΔ hW ↦ ?_, fun W hΔ hW ↦ ?_⟩
  · rw [conductor_eq_prod_primeFactors hbounds hΔ hW, curveWeightedRadical, weightedRadical]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_⟩
    have h := integralConductorExponent_bounds hbounds hΔ hW hp
    split_ifs with hc
    · exact pow_dvd_pow p (h.2 hc).1
    · rw [h.1 hc, pow_one]
  · rw [conductor_eq_prod_primeFactors hbounds hΔ hW, curveWeightedRadical, weightedRadical]
    calc ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ integralConductorExponent W p
        ∣ ∏ p ∈ W.Δ.natAbs.primeFactors,
            ((if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * p ^ padicValNat p 1728) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have h := integralConductorExponent_bounds hbounds hΔ hW hp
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
          exact mul_dvd_mul_right (prod_pow_padicValNat_dvd (by norm_num) _
            fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _

-- Not a source declaration · adapted. P.M64755, lines 67–74, composes the same two steps after
-- discharging the three local facts by Tate's algorithm.
/-- Under `OggFormula`, `TateNormalFormExists` and `AdditiveDiscValuationBound`, every
globally minimal integral `W` with `Δ ≠ 0` has conductor `N` with `1 ≤ N`,
`curveWeightedRadical W ∣ N` and `N ∣ 1728 * curveWeightedRadical W`. -/
theorem conductorComparison_of_tateData (hOgg : OggFormula) (hTate : TateNormalFormExists)
    (hAdd : AdditiveDiscValuationBound) :
    WeightedRadicalDividesConductor ∧ ConductorDividesWeightedRadical :=
  conductorComparison_of_exponentBounds (exponentBounds_of_tateData hOgg hTate hAdd)

end SzpiroRationals
