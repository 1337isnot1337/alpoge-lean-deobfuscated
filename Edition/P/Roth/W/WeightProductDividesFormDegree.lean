/- Reading edition
Proves a * b ∣ δ for Data2 a b δ Φ. If a = 1 and b = 1 this is trivial; otherwise
support monomials missing X 0 and X 1, weighted homogeneity of Φ of weighted
degree δ, and coprimality of a and b give b ∣ δ, a ∣ δ, hence a * b ∣ δ.
Warnings: archive field names are misleading and unchanged — wittAdditionPullback
is Nat.Coprime a b (no Witt addition or pullback), iso is
IsWeightedHomogeneous (wt a b) Φ δ (not an isomorphism), and hTrivialOrCoprime's
second disjunct is ¬ X 0 ∣ Φ ∧ ¬ X 1 ∣ Φ, not coprimality.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

private theorem weight_fin_two4 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

private theorem exists_support_zero_of_not_X_dvd {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
    (h : ¬ (X i : MvPolynomial (Fin 2) R) ∣ f) : ∃ m ∈ f.support, m i = 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (hc m hm)
  rw [show (X i : MvPolynomial (Fin 2) R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul,
    add_tsub_cancel_of_le hle]

theorem weight_product_dvd_degree : WeightProductDividesDegree := by
  intro a b δ Φ hD
  rcases hD.hTrivialOrCoprime with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := exists_support_zero_of_not_X_dvd 0 h0
    obtain ⟨n, hn, hn1⟩ := exists_support_zero_of_not_X_dvd 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [weight_fin_two4, hm0] at e1
    rw [weight_fin_two4, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.wittAdditionPullback.mul_dvd_of_dvd_of_dvd ha hb

end ArithmeticCore.Roth2.MonicPolynomialData
