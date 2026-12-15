/- Reading edition
Shows that monomials under the Newton line are linearly independent at a place where x and
y have coprime pole orders. Differentiating the plane equation's coefficients gives a
relation when the derivation kills x and y.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts

open ArithmeticCore.ValuedFunctionFields

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem monomials_linear_independent (hL : FunctionFieldInputs) (P : Place5 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.order3 x = -m) (hym : P.order3 y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ le_ack_five_factorial_add m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ le_ack_five_factorial_add m n, e p = 0 := by
  classical
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hC := hL.valZero
  have hinj : ∀ p ∈ le_ack_five_factorial_add m n, ∀ q ∈ le_ack_five_factorial_add m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have hCoprime : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := hCoprime.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have hq2Lt : q.2 < m := hq.1.2
    have htZero : t = 0 := by
      by_contra htZero
      rcases lt_or_gt_of_ne htZero with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst htZero
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have hValTerm : ∀ p ∈ le_ack_five_factorial_add m n, e p ≠ 0 →
      P.order3 (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.order_const_mul hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.order_pow18 hM hx, P.order_pow18 hM hy, hxm, hym]
    push_cast
    ring
  intro p hp
  by_contra hNonzero
  have hSuppNonempty : ((le_ack_five_factorial_add m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, hNonzero⟩⟩
  obtain ⟨p0, hp0Mem, hmax⟩ :=
    ((le_ack_five_factorial_add m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) hSuppNonempty
  obtain ⟨hp0, hep0Ne⟩ := Finset.mem_filter.mp hp0Mem
  have hRest : P.OrderAtLeast3 (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (le_ack_five_factorial_add m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.bounded_sum27 hA
    intro q hq
    obtain ⟨hqNeBase, hq⟩ := Finset.mem_erase.mp hq
    by_cases hqNe17 : e q = 0
    · left
      simp [hqNe17]
    · right
      rw [hValTerm q hq hqNe17]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, hqNe17⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => hqNeBase (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (le_ack_five_factorial_add m n) _ hp0] at he
  have hEqNeg := eq_neg_of_add_eq_zero_left he
  have hGeNeg := P.bounded_neg7 hM hRest
  rw [← hEqNeg] at hGeNeg
  have hTermNe : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hep0Ne) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases hGeNeg with h | h
  · exact hTermNe h
  · rw [hValTerm p0 hp0 hep0Ne] at h
    omega

omit [IsCurveFunctionField k F] in
theorem coefficient_derivative_relation {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : ExtendsDerivation d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (planeCurvePolynomial m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ le_ack_five_factorial_add m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have hPowZero : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (planeCurvePolynomial m n c)) = 0 := by rw [heq, map_zero]
  simp only [planeCurvePolynomial, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [hPowZero y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, hPowZero x hax, hPowZero y hay, hl]
  simp only [smul_eq_mul]
  ring

end ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts
