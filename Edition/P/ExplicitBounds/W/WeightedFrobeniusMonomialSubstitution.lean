/- Reading edition
Constructs a monomial substitution involving successive powers of p, computes its weights,
and expands substituted polynomials over their original support.
-/

import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup

noncomputable section

namespace ArithBounds.Construction6

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials

private def frobeniusProductExponent (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) : WittVarIndex s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 +
    Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

private def frobeniusProductMonomial (p : ℕ) {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (WittVarIndex s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

private theorem frobenius_product_eq_monomial (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (v : Fin s × Fin m) :
    (frobeniusProductMonomial p v : MvPolynomial (WittVarIndex s m) R) =
      monomial (frobeniusProductExponent p v) 1 := by
  simp [frobeniusProductMonomial, frobeniusProductExponent, X, monomial_pow, monomial_mul_monomial]

private theorem weight_frobenius_product_exponent (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (wittVarWeight p) (frobeniusProductExponent p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [frobeniusProductExponent, wittVarWeight, Finsupp.weight_single]
  ring

private theorem bind_frobenius_product_eq_sum (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (q : WittChartPoly R s m) :
    bind₁ (frobeniusProductMonomial p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • frobeniusProductExponent p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, bind₁_monomial, frobenius_product_eq_monomial, monomial_pow, one_pow,
    ← monomial_sum_one, C_mul_monomial, mul_one]

theorem weighted_frobenius_substitution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    TrivialReductionFromHomogenization p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨bind₁ (frobeniusProductMonomial p) q, fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [bind_frobenius_product_eq_sum, coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [coeff_monomial]
    split_ifs
    exacts [hq b, V.zero_mem]
  · rw [bind_frobenius_product_eq_sum] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
    rw [Finset.mem_singleton.mp (support_monomial_subset hab)]
    calc _ = ∑ v ∈ b.support, b v * (2 * p ^ (v.2 + 1 : ℕ)) := by
          simp [map_sum, map_nsmul, weight_frobenius_product_exponent]
      _ ≤ 2 * ∑ v ∈ b.support, b v * chartLevelWeight p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
            _ ≤ _ := by rw [chartLevelWeight]; gcongr; omega
      _ ≤ 2 * W := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using Nat.mul_le_mul_left 2 (hW b hb)
  · intro A _ _ f x u' u x' t hx' _ ht hxu
    have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by simpa using hxu
    have hinv : ∀ i, x' i = t i := fun i => by
      have h := hx' i
      rw [hcoeff i 0 (Nat.zero_le m)] at h
      linear_combination t i * h - x' i * (by simpa using ht i : t i * (u' i).coeff 0 = 1)
    rw [pow_zero, one_mul, ← coe_eval₂Hom, ← coe_eval₂Hom, eval₂Hom_bind₁]
    congr 2
    funext v
    simp [frobeniusProductMonomial, wittCoordinateAssignment, hinv, hcoeff v.1 (v.2 + 1) v.2.isLt]

end ArithBounds.Construction6
