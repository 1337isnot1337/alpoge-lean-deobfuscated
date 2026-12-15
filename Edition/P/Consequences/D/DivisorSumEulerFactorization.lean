/- Reading edition
Constructs a multiplicative arithmetic function from prime exponent weights and factors
its divisor sum into a product of finite local sums.
-/

module

public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def factorizationWeight (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma factorization_weight_apply (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    factorizationWeight g n = n.factorization.prod g := by
  simp [factorizationWeight, hn]

private lemma factorization_weight_multiplicative (g : ℕ → ℕ → R) :
    (factorizationWeight g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [factorization_weight_apply], ?_⟩
  intro m n hm hn hmn
  rw [factorization_weight_apply g (mul_ne_zero hm hn), factorization_weight_apply g hm,
    factorization_weight_apply g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem divisor_sum_eq_product_local_sums : DivisorSumEulerProduct := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (factorization_weight_multiplicative g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * factorizationWeight g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (factorization_weight_apply g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end ArithmeticResults.ConductorCount2
