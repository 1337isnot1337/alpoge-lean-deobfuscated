/- Reading edition
Bounds discriminants to find explicitly bounded primes where separable integer polynomials
have p-adic roots, and proves kernel-realization and nilpotent power vanishing facts for
matrices.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.W
open Polynomial IntermediateField
def resultantBound (B : ℕ) : ℕ := (B + B).factorial * (B * (B + 1) + 1) ^ (B + B) + B + 3
def factorialHeightBound (B : ℕ) : ℕ := 2 * B + (B + 1) * (B * (B * (resultantBound B).factorial * (B + 1) + 1) ^ B)
theorem nat_abs_resultant_derivative_le {f : ℤ[X]} {B : ℕ} (hd : f.natDegree ≤ B) (hc : ∀ i, |f.coeff i| ≤ B) : (f.resultant f.derivative).natAbs ≤ resultantBound B := by
  have d := add_le_add hd ((natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hd))
  have := Matrix.det_le (abv := .abs) (A := f.sylvester f.derivative f.natDegree f.derivative.natDegree) (x := B * (B + 1) + 1) fun i j => by
    have b : (0 : ℤ) ≤ B := B.cast_nonneg
    refine j.addCases (fun j => ?_) fun j => ?_ <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, AbsoluteValue.abs_apply] <;> split_ifs with u
    · rw [coeff_derivative, abs_mul]
      have : ((i - j : ℕ) : ℤ) ≤ B := Nat.cast_le.2 (by have := u.2; have := natDegree_derivative_le f; omega)
      exact (mul_le_mul (hc _) (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) b).trans (le_add_of_nonneg_right zero_le_one)
    · rw [abs_zero]; positivity
    · exact (hc _).trans (by nlinarith)
    · rw [abs_zero]; positivity
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  refine le_trans this ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_le_mul (Nat.cast_le.2 (Nat.factorial_le d)) (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) d) (by positivity) (by positivity)
theorem exists_padic_root {f : ℤ[X]} (d0 : f.natDegree ≠ 0) (sp : (f.map (algebraMap ℤ ℚ)).Separable) {B : ℕ} (hd : f.natDegree ≤ B)
    (hc : ∀ i, |f.coeff i| ≤ B) : ∃ (r : ℕ) (_ : Fact r.Prime), B < r ∧ r ≤ factorialHeightBound B ∧ ∃ z : ℤ_[r], aeval z f = 0 := by
  by_cases c0 : f.coeff 0 = 0
  · obtain ⟨r, p, a, b⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
    exact ⟨r, ⟨p⟩, a, b.trans le_self_add, 0, by rw [aeval_def, eval₂_at_zero, c0, map_zero]⟩
  have i := (algebraMap ℤ ℚ).injective_int
  have hResultantNeZero : f.resultant f.derivative ≠ 0 := fun z => resultant_ne_zero _ _ sp (by
    rw [derivative_map, natDegree_map_eq_of_injective i, natDegree_map_eq_of_injective i, resultant_map_map, z, map_zero])
  obtain ⟨u, w, -, -, b⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (.inl d0)
  have hDegreeBound := nat_abs_resultant_derivative_le hd hc
  have hBAddThreeLe : B + 3 ≤ resultantBound B := by rw [resultantBound]; omega
  have M2 := Nat.self_le_factorial (resultantBound B)
  have M0 : f.coeff 0 * (resultantBound B).factorial ≠ 0 := mul_ne_zero c0 (by omega)
  obtain ⟨t, hDivXEvalNeZero⟩ : ∃ t : Fin (B + 1), f.divX.eval (f.coeff 0 * (resultantBound B).factorial * (t + 1)) ≠ 0 := not_forall.1 fun z => d0 (by
    rw [divX_eq_zero_iff.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (fun s t e => Fin.ext (by
      simpa using mul_left_cancel₀ M0 e)) z (by rw [Fintype.card_fin]; have := @natDegree_divX_le _ _ f; omega)), natDegree_C])
  have a1 : |f.coeff 0 * (resultantBound B).factorial * (t + 1)| ≤ B * (resultantBound B).factorial * (B + 1) + 1 := by
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (a := (t + 1 : ℤ)) (by omega)]
    exact le_add_of_le_of_nonneg (mul_le_mul (mul_le_mul_of_nonneg_right (hc 0) (by omega)) (by omega) (by omega) (by positivity)) zero_le_one
  have a2 := congrArg (eval (f.coeff 0 * (resultantBound B).factorial * (t + 1))) (X_mul_divX_add f)
  rw [eval_add, eval_mul, eval_X, eval_C, mul_assoc, mul_assoc, ← mul_add_one] at a2
  replace hDivXEvalNeZero := Int.natAbs_pos.2 (mul_ne_zero (show (t + 1 : ℤ) ≠ 0 by omega) hDivXEvalNeZero)
  generalize f.coeff 0 * (resultantBound B).factorial * (t + 1) = a at a1 a2 hDivXEvalNeZero
  generalize (t + 1) * f.divX.eval a = g at a2 hDivXEvalNeZero
  have a3 := Int.natAbs_mul (resultantBound B).factorial g
  have hFactorialLeMul := Nat.le_mul_of_pos_right (resultantBound B).factorial hDivXEvalNeZero
  rw [Int.natAbs_natCast] at a3
  obtain ⟨l, lp, hPrimeDvdNatAbs⟩ := Nat.exists_prime_and_dvd (show ((resultantBound B).factorial * g + 1).natAbs ≠ 1 by omega)
  have hPrimeDvdInt := Int.natCast_dvd.2 hPrimeDvdNatAbs
  have l1 : resultantBound B < l := not_le.1 fun k => lp.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1
    ((dvd_add_right ((Int.natCast_dvd_natCast.2 (lp.dvd_factorial.2 k)).mul_right g)).1 hPrimeDvdInt)))
  replace hPrimeDvdInt : (l : ℤ) ∣ f.eval a := a2 ▸ hPrimeDvdInt.mul_left _
  have := Fact.mk lp
  have ev : ∀ p : ℤ[X], ‖aeval (a : ℤ_[l]) p‖ < 1 ↔ (l : ℤ) ∣ p.eval a := fun p => by
    rw [show aeval (a : ℤ_[l]) p = (p.eval a : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval a p, PadicInt.norm_int_lt_one_iff_dvd]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := f) (a := (a : ℤ_[l])) (by
    rw [(PadicInt.norm_le_one _).eq_or_lt.resolve_right (mt (ev (derivative _)).1 fun k => (hDegreeBound.trans_lt l1).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.2 hResultantNeZero) (Int.natCast_dvd.1 (by
        have := congrArg (eval a) b
        rw [eval_add, eval_mul, eval_mul, eval_C] at this
        exact this ▸ (hPrimeDvdInt.mul_right _).add (k.mul_right _))))), one_pow]
    exact (ev _).2 hPrimeDvdInt)
  refine ⟨l, this, by omega, le_trans ?_ le_add_self, z, hz⟩
  rw [← Nat.cast_le (α := ℤ)]
  refine (Int.le_of_dvd (abs_pos.2 (a2 ▸ mul_ne_zero c0 (by omega))) ((dvd_abs _ _).2 hPrimeDvdInt)).trans ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k m => (abs_mul _ _).trans_le (mul_le_mul (hc k)
    ((abs_pow a k).trans_le ((pow_le_pow_left₀ (abs_nonneg a) a1 k).trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity))
      (Finset.mem_range_succ_iff.1 m)))) (abs_nonneg _) B.cast_nonneg)).trans_eq (by simp))
theorem copyIndex {ζ : ℂ} (i : IsIntegral ℤ ζ) {R : ℕ} (hd : (minpoly ℤ ζ).natDegree ≤ R) (h : ∀ z : ℂ, aeval z (minpoly ℤ ζ) = 0 → ‖z‖ ≤ R + 1) :
    ∃ (r : ℕ) (_ : Fact r.Prime), R < r ∧ r ≤ factorialHeightBound ((R + 1) ^ R * 2 ^ R) ∧ Nonempty (ℚ⟮ζ⟯ →+* ℚ_[r]) := by
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have b : R ≤ (R + 1) ^ R * 2 ^ R := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨l, _, l1, hPrimeAux, z, hz⟩ := exists_padic_root (minpoly.natDegree_pos i).ne' (e ▸ (minpoly.irreducible i.tower_top).separable) (hd.trans b) fun k => by
    have := coeff_le_of_roots_le (f := algebraMap ℚ ℂ) (B := R + 1) k (minpoly.monic i.tower_top) (IsAlgClosed.splits _) fun z m =>
      h z (by rw [← aeval_map_algebraMap ℚ, ← e, ← eval_map_algebraMap]; exact isRoot_of_mem_roots m)
    rw [e, (minpoly.monic i).natDegree_map, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at this
    exact_mod_cast this.trans (show _ ≤ ((R : ℝ) + 1) ^ R * (2 ^ R : ℕ) from mul_le_mul (pow_le_pow_right₀ (by simp) (by omega))
      (Nat.cast_le.2 ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd))) (by positivity) (by positivity))
  exact ⟨l, ‹_›, b.trans_lt l1, hPrimeAux, ⟨((adjoin.powerBasis (i.tower_top (A := ℚ))).lift (algebraMap ℤ_[l] ℚ_[l] z) (by
    rw [adjoin.powerBasis_gen, minpoly_gen, e, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero])).toRingHom⟩⟩
open Matrix
theorem exists_matrix_kernel_eq2 {K : Type} [Field K] {n : ℕ} (W : Submodule K (Fin n → K)) : ∃ M : Matrix (Fin n) (Fin n) K, ∀ x, M *ᵥ x = 0 ↔ x ∈ W := by
  obtain ⟨g, e⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  exact ⟨LinearMap.toMatrix' (g ∘ₗ W.mkQ), fun x => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, map_eq_zero_iff g (Function.LeftInverse.injective (LinearMap.congr_fun e)),
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]⟩
theorem nilpotent_pow_dim_eq_zero2 {K : Type} [Field K] {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (h : IsNilpotent M) : M ^ n = 0 := by
  simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] using M.aeval_self_charpoly
theorem norm_le_one_of_factorial_mul_integral {r R : ℕ} [Fact r.Prime] {z : ℚ_[r]} (h : IsIntegral ℤ (R.factorial * z)) (l : R < r) : ‖z‖ ≤ 1 := by
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := ℤ_[r]))
  have : ‖(R.factorial : ℚ_[r])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2
    (mt (Nat.Prime.dvd_factorial Fact.out).1 l.not_ge))
  rw [← one_mul ‖z‖, ← this, ← norm_mul, ← e, this]; exact y.2

end PureShimuraBounds2.W
