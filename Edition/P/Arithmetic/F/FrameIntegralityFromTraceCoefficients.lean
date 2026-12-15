/- Reading edition
Shows an element with regular differential coefficients lies in the local integral closure
when scaled trace polynomials of its powers are integral at a place, and similarly for its
quotient by a bounded scalar.
-/

module
public import P.Arithmetic.F.FrameOrderRingsAndIntegralCoefficients

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem mem_integral_closure_of_trace_integral {u : K} (hu : η.IsIntegralOverParameter u) {n : ℕ} (hn : η.degree3 ≤ n)
    (h : ∀ j, j < η.degree3 → HasIntegralCoeffs l (((n.factorial : F)⁻¹) • η.tracePoly (u ^ (j + 1)))) :
    u ∈ η.localIntegralClosure l := by
  have hP := charPoly_monic (η := η) u
  have hCoeff := natDegree_charPoly (η := η) u
  have key : ∀ j, j ≤ η.degree3 → aeval η.T ((η.charPoly u).coeff (η.degree3 - j)) ∈ η.localIntegralClosure l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← hCoeff, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have hjNeZero : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.charPoly u).coeff (η.degree3 - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.charPoly u).coeff (η.degree3 - i) * ((n.factorial : F)⁻¹ • η.tracePoly (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.charPoly_newton_identity hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.charPoly u).coeff (η.degree3 - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (aeval_mem_order_ring ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine mem_order_ring_iff_monic_equation.2 ⟨η.charPoly u, hP, fun k => ?_, hu.aevalAeval_charPoly_eq_zero⟩
  rcases le_or_gt k η.degree3 with hk | hk
  · have := key (η.degree3 - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact integral_coeffs_of_aeval_mem_order this
  · rw [coeff_eq_zero_of_natDegree_lt (hCoeff ▸ hk)]
    intro i
    simp

theorem inv_smul_mem_integral_closure {u : K} (hu : u ∈ η.localIntegralClosure l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.degree3 ≤ n)
    (h : ∀ j, j < η.degree3 → HasIntegralCoeffs l (((n.factorial : F) * c ^ n)⁻¹ • η.tracePoly (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.localIntegralClosure l := by
  have hu' := integral_of_mem_order_ring hu
  refine mem_integral_closure_of_trace_integral (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, tracePoly_smul (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.tracePoly (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.tracePoly (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine integral_coeffs_of_aeval_mem_order (η := η) ?_
  rw [map_smul]
  exact smul_mem_order_ring (by rw [map_pow]; exact pow_le_one' hc _) (aeval_mem_order_ring (h j hj))

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
