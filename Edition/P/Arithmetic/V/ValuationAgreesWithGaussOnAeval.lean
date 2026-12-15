/- Reading edition
Shows a valuation on the function field restricts to the Gauss valuation on polynomial
evaluations at a generator, using algebraic closedness of the base and a polynomial
hypothesis.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_eq_gauss_on_aeval : GaussPolynomialNormStep := by
  intro hP L Ω F _ _ _ _ _ b hb w z h
  have hPb := hP L Ω b hb
  have := hb.closed
  have h1 : ∀ p, w (aeval z p) = gaussNorm2 b p := fun p => by
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => simp [(hPb.zero 0).2 rfl]
    | unit u hu =>
      obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
      rw [aeval_C, (h c).1, hPb.const]
    | mul p q _ hq ih =>
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible hq).ne'
      obtain ⟨u, rfl⟩ := dvd_iff_isRoot.2 hc
      obtain ⟨e, -, rfl⟩ := Polynomial.isUnit_iff.1 ((hq.isUnit_or_isUnit rfl).resolve_left (not_isUnit_X_sub_C c))
      simp only [map_mul, map_sub, aeval_X, aeval_C, hPb.mul, hPb.lin, hPb.const, ih, (h c).2, (h e).1]
  have h2 : Transcendental Ω z := fun ⟨p, hp, h0⟩ => hp ((hPb.zero p).1 (by rw [← h1, h0, map_zero]))
  refine ⟨h1, h2, fun J _ r => ?_⟩
  have one : ∀ r : Ω⟮z⟯, ∃ p q : Polynomial Ω, gaussNorm2 b q = 1 ∧ (r : F) * aeval z q = aeval z p := fun r => by
    obtain ⟨p, q, hr⟩ := (mem_adjoin_simple_iff Ω r.1).1 r.2
    by_cases hq : q = 0
    · exact ⟨0, C 1, by rw [hPb.const, map_one], by simp [hr, hq]⟩
    · obtain ⟨k, hk⟩ := hPb.exists_gauss_norm_eq_weighted_coeff q
      have hValNeZero : gaussNorm2 b q ≠ 0 := fun h0 => hq ((hPb.zero q).1 h0)
      have q0 : aeval z q ≠ 0 := fun h0 => h2 ⟨q, hq, h0⟩
      refine ⟨C (q.coeff k)⁻¹ * p, C (q.coeff k)⁻¹ * q,
        by rw [hPb.mul, hPb.const, map_inv₀, ← hk, inv_mul_cancel₀ hValNeZero], ?_⟩
      rw [hr, map_mul, map_mul]
      field_simp
  choose p q hq hr using one
  have := Fintype.ofFinite J
  have hQ : gaussNorm2 b (∏ j, q (r j)) = 1 := by simp [← h1, map_prod, fun j => (h1 _).trans (hq (r j))]
  refine ⟨fun j => p (r j) * ∏ i ∈ Finset.univ.erase j, q (r i), _, hQ, fun j => ?_⟩
  have e : (r j : F) * aeval z (∏ j, q (r j)) = aeval z (p (r j) * ∏ i ∈ Finset.univ.erase j, q (r i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, ← mul_assoc, hr]
  exact ⟨by rw [← h1, ← e, map_mul, h1, hQ, mul_one], e⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
