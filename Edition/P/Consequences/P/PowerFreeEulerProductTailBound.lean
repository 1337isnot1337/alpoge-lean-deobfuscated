/- Reading edition
P.M45160 · Cutting off the product for the density of power-free values

For an integer polynomial f and a natural number k, let r(q) be the number of residues
0 ≤ m < q with q ∣ f(m), and for a cutoff z let

  P_z = product over the primes p ≤ z of (1 − r(p^k) / p^k).

The factors lie between 0 and 1, so P_z does not increase with z. The density c is defined as
the infimum of all P_z. Let k ≥ 2, let f be separable over ℚ of degree d, and let all
coefficients be at most H in absolute value. If z ≥ B(d, H) + d, with B(d, H) as in P.M50122,
then z is positive and

  0 ≤ P_z − c ≤ d / z.

Write u f + v f' = D with 0 < |D| ≤ B(d, H). A prime p > z does not divide D, so P.M34258 gives
r(p^k) ≤ d, and r(p^k) / p^k ≤ d / p² because k ≥ 2 (lines 38–47 and 145–153).

For w ≥ z the product P_w is P_z times the factors for z < p ≤ w (lines 129–140). Those factors
multiply to at least 1 minus the sum of the r(p^k) / p^k (lines 49–61), and the sum of 1/i² over
z < i ≤ w is at most 1/z by telescoping (lines 83–104). Therefore

  P_w ≥ P_z (1 − d/z) ≥ P_z − d/z,

where the last step uses P_z ≤ 1 (lines 154–178). This holds for every w, and hence for the
infimum.

P.M15945 applies this with a cutoff z ≥ 18 (d + 1)(b + 1).
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private def powerFreeLocalFactor (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def partialPowerFreeProduct (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, powerFreeLocalFactor f k p

private theorem root_count_le_modulus (f : ℤ[X]) (q : ℕ) : residueRootCount f q ≤ q := by
  unfold residueRootCount
  exact (card_filter_le _ _).trans (card_range q).le

private theorem root_ratio_mem_unit_interval (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := root_count_le_modulus f (p ^ k)
  exact_mod_cast this

private theorem power_free_local_factor_nonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ powerFreeLocalFactor f k p :=
  sub_nonneg.2 (root_ratio_mem_unit_interval f k hp).2

private theorem power_free_local_factor_le_one (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    powerFreeLocalFactor f k p ≤ 1 :=
  sub_le_self _ (root_ratio_mem_unit_interval f k hp).1

private theorem root_ratio_le_mul_inv_sq (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : residueRootCount f (p ^ k) ≤ r) :
    (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem one_sub_sum_le_prod_one_sub (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have hALe := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hALe), mul_nonneg ha0 hs0]

private theorem partial_product_mem_unit_interval (f : ℤ[X]) (k z : ℕ) :
    0 ≤ partialPowerFreeProduct f k z ∧ partialPowerFreeProduct f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => power_free_local_factor_nonneg f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => power_free_local_factor_nonneg f k (mem_filter.1 hp).2)
      fun _ hp => power_free_local_factor_le_one f k (mem_filter.1 hp).2⟩

private theorem partial_product_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    partialPowerFreeProduct f k w ≤ partialPowerFreeProduct f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold partialPowerFreeProduct
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact power_free_local_factor_nonneg f k (mem_filter.1 hp).2
  · exact power_free_local_factor_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact power_free_local_factor_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem sum_inv_sq_le_inv_sub_inv (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n hzBound ih =>
    rw [sum_Ioc_succ_top hzBound]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans hzBound
    have hInvSqLe : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_inv_sq_le_inv (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := sum_inv_sq_le_inv_sub_inv z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem product_tail_bound_of_bezout_roots : EulerTailFromBezoutAndRoots := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, hDBound, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have hDNatAbsLe : D.natAbs ≤ univariateBezoutBound d H := by
    rw [Int.abs_eq_natAbs] at hDBound
    exact_mod_cast hDBound
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have hOneLeZ : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hOneLeZ
  have hDivNonneg : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ partialPowerFreeProduct f k z - ⨅ w : ℕ, partialPowerFreeProduct f k w ∧
    partialPowerFreeProduct f k z - ⨅ w : ℕ, partialPowerFreeProduct f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (partialPowerFreeProduct f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (partial_product_mem_unit_interval f k w).1
  have hProdLower : ∀ w, partialPowerFreeProduct f k z - (d : ℝ) / z ≤ partialPowerFreeProduct f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := partial_product_antitone f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : partialPowerFreeProduct f k w =
        partialPowerFreeProduct f k z * ∏ p ∈ T, powerFreeLocalFactor f k p := by
      unfold partialPowerFreeProduct
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have hTPrimes : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have hLocalBound : ∀ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := hTPrimes p hp
      have hpNotDvd : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact root_ratio_le_mul_inv_sq f hk hpp (hR f u v D p k hpp (by omega) hUV hpNotDvd)
    have hsum : ∑ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hLocalBound
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := hTPrimes p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_inv z hOneLeZ w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have hProdTLower : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, powerFreeLocalFactor f k p := by
      have := one_sub_sum_le_prod_one_sub T
        (fun p => (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (root_ratio_mem_unit_interval f k (hTPrimes p hp).1).1)
        (fun p hp => (root_ratio_mem_unit_interval f k (hTPrimes p hp).1).2)
      unfold powerFreeLocalFactor
      linarith
    obtain ⟨hP0, hP1⟩ := partial_product_mem_unit_interval f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hProdTLower hP0
    have h2 : partialPowerFreeProduct f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left hDivNonneg hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf hProdLower
  linarith

end ArithmeticResults.PolynomialSieveBounds
