/- Reading edition
Computes a coefficient of a sum of scaled powers of variables, then shows that if a
product of linear and l-th power forms vanishes mod a prime above l, one congruence family
holds.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma coeff_single_sum_pow_mul_C {R : Type*} [CommSemiring R] {α : Type*} (s : Finset α)
    (c : α → R) {n : ℕ} (hn : n ≠ 0) {b : α} (hb : b ∈ s) :
    (∑ a ∈ s, MvPolynomial.X a ^ n * MvPolynomial.C (c a)).coeff (Finsupp.single b n) = c b := by
  classical
  simp_rw [MvPolynomial.coeff_sum, mul_comm (MvPolynomial.X _ ^ n),
    MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    Finsupp.single_left_inj hn]
  simp [hb]

theorem congr_or_pow_congr_of_product_coeffs {M : Type} [Field M] [NumberField M] {l : ℕ} (hl : l.Prime)
    (w' : HeightOneSpectrum (𝓞 M)) (hlMemIdeal : ((l : 𝓞 M)) ∈ w'.asIdeal) {α : Type} (s : Finset α)
    (x y z : α → 𝓞 M)
    (h : ∀ m, ((∑ a ∈ s, MvPolynomial.X a * MvPolynomial.C (x a - y a ^ l)) *
      ((∑ a ∈ s, MvPolynomial.X a * MvPolynomial.C (x a)) ^ l -
        ∑ a ∈ s, MvPolynomial.X a ^ l * MvPolynomial.C (z a))).coeff m ∈ w'.asIdeal) :
    (∀ a ∈ s, x a - y a ^ l ∈ w'.asIdeal) ∨ (∀ a ∈ s, x a ^ l - z a ∈ w'.asIdeal) := by
  classical
  have := Fact.mk hl
  set q := Ideal.Quotient.mk w'.asIdeal
  have : CharP (𝓞 M ⧸ w'.asIdeal) l := (CharP.charP_iff_prime_eq_zero hl).2 <| by
    simpa using (Ideal.Quotient.eq_zero_iff_mem).2 hlMemIdeal
  have hLowerBound : l ≠ 0 := hl.ne_zero
  have hmem : ∀ c : 𝓞 M, q c = 0 ↔ c ∈ w'.asIdeal := fun c => Ideal.Quotient.eq_zero_iff_mem
  have hProdBound : (∑ a ∈ s, MvPolynomial.X a * MvPolynomial.C (q (x a - y a ^ l))) *
      (∑ a ∈ s, MvPolynomial.X a ^ l * MvPolynomial.C (q (x a) ^ l - q (z a))) = 0 := by
    have h0 : MvPolynomial.map q ((∑ a ∈ s, MvPolynomial.X a * MvPolynomial.C (x a - y a ^ l)) *
        ((∑ a ∈ s, MvPolynomial.X a * MvPolynomial.C (x a)) ^ l -
          ∑ a ∈ s, MvPolynomial.X a ^ l * MvPolynomial.C (z a))) = 0 := by
      ext m
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
      exact (hmem _).2 (h m)
    simp only [map_mul, map_sub, map_pow, map_sum, MvPolynomial.map_X, MvPolynomial.map_C] at h0
    rw [sum_pow_char, ← Finset.sum_sub_distrib] at h0
    simpa only [mul_pow, ← map_pow, ← mul_sub, ← map_sub] using h0
  rcases mul_eq_zero.1 hProdBound with h1 | h2
  · left
    intro a ha
    have := congrArg (fun P : MvPolynomial α (𝓞 M ⧸ w'.asIdeal) => P.coeff (Finsupp.single a 1)) h1
    simp only [AddMonoidAlgebra.coeff_zero] at this
    have key := coeff_single_sum_pow_mul_C s (fun a => q (x a - y a ^ l)) one_ne_zero ha
    simp only [pow_one] at key
    rw [← hmem, ← key]
    exact this
  · right
    intro a ha
    have := congrArg (fun P : MvPolynomial α (𝓞 M ⧸ w'.asIdeal) => P.coeff (Finsupp.single a l)) h2
    simp only [AddMonoidAlgebra.coeff_zero, coeff_single_sum_pow_mul_C s _ hLowerBound ha] at this
    rw [← hmem, map_sub, map_pow]
    exact this

end ArithmeticResults
