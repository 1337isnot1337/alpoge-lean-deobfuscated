/- Reading edition
Partitions sieved primes by admissible residue classes and combines their assumed
asymptotic counts to obtain the normalized prime density limit.
-/

module
public import P.Arithmetic.S.SquarefreePrimeDensityDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace SievedPrimeDensityLimit

theorem one_le_sieve_modulus (z : ℕ) : 1 ≤ sieveModulus z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem sieved_prime_count_eq_sum (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) =
      ∑ a ∈ admissibleResidues f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z = a % sieveModulus z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % sieveModulus z)) (t := admissibleResidues f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have hQEstimate : a % sieveModulus z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, hQEstimate]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end SievedPrimeDensityLimit

theorem sieved_prime_density_limit : SievedPrimeDensityLimit := by
  intro hInput20 f z
  have hQ := SievedPrimeDensityLimit.one_le_sieve_modulus z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ admissibleResidues f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z = a % sieveModulus z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ admissibleResidues f z, 1 / ((sieveModulus z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => hInput20 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ admissibleResidues f z, 1 / ((sieveModulus z).totient : ℝ) = sieveDensity f z := by
    rw [Finset.sum_const, nsmul_eq_mul, sieveDensity, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [SievedPrimeDensityLimit.sieved_prime_count_eq_sum, Finset.sum_mul, Finset.sum_div]

end ArithmeticCore.PolynomialValues2
