/- Reading edition
Expands homogeneous binary forms by their coefficients and uses dehomogenization to
establish a vanishing criterion at distinct projective points.
-/

module
public import P.Arithmetic.C.CoefficientDescentToSubfield
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

namespace BinaryFormVanishing

variable {F : Type} [Field F]

def binaryCoeff2 (D : MvPolynomial (Fin 2) F) (n i : ℕ) : F :=
  D.coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i))

def binaryCoeffPolynomial (D : MvPolynomial (Fin 2) F) (n m : ℕ) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (binaryCoeff2 D n i) * Polynomial.X ^ (i : ℕ)

theorem support_exponents_of_homogeneous {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ D.support) :
    d 0 ≤ n ∧ d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
  have h := hD (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  refine ⟨by omega, ?_⟩
  ext j
  fin_cases j
  · simp
  · simp; omega

theorem eval_eq_sum_binaryCoeff {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F) :
    eval y D = ∑ i : Fin (n + 1), binaryCoeff2 D n i * (y 0 ^ (i : ℕ) * y 1 ^ (n - i)) := by
  classical
  set g : Fin (n + 1) → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (n - i) with hg
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun d => d 0) hij
    simpa [g, Fin.val_inj] using this
  have hsub : D.support ⊆ Finset.univ.image g := by
    intro d hd
    obtain ⟨hle, hDEq8⟩ := support_exponents_of_homogeneous hD hd
    exact Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, hDEq8.symm⟩
  rw [eval_eq', Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]),
    Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, binaryCoeff2, Fin.prod_univ_two]

theorem eq_zero_of_binary_coeffs_eq_zero {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    (h : ∀ i : Fin (n + 1), binaryCoeff2 D n i = 0) : D = 0 := by
  ext d
  by_contra hNonzero
  obtain ⟨hle, hDEq8⟩ := support_exponents_of_homogeneous hD (mem_support_iff.mpr hNonzero)
  exact hNonzero (by rw [AddMonoidAlgebra.coeff_zero]; rw [hDEq8]; exact h ⟨d 0, by omega⟩)

theorem coeff_binaryCoeffPolynomial (D : MvPolynomial (Fin 2) F) (n m : ℕ) (j : Fin m) :
    (binaryCoeffPolynomial D n m).coeff j = binaryCoeff2 D n j := by
  classical
  simp [binaryCoeffPolynomial, Polynomial.finsetSum_coeff, Fin.val_inj]

theorem eval_eq_pow_mul_dehomogenize {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F)
    (hy : y 1 ≠ 0) : eval y D = y 1 ^ n * (binaryCoeffPolynomial D n (n + 1)).eval (y 0 / y 1) := by
  rw [eval_eq_sum_binaryCoeff hD, binaryCoeffPolynomial, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPowSplit : y 1 ^ n = y 1 ^ (i : ℕ) * y 1 ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
  rw [hPowSplit]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  field_simp

theorem dehomogenize_drop_zero_top_coeff {D : MvPolynomial (Fin 2) F} {n : ℕ} (h : binaryCoeff2 D n n = 0) :
    binaryCoeffPolynomial D n (n + 1) = binaryCoeffPolynomial D n n := by
  simp [binaryCoeffPolynomial, Fin.sum_univ_castSucc, h]

theorem ratios_ne_of_det_ne_zero {y z : Fin 2 → F} (hy : y 1 ≠ 0) (hz : z 1 ≠ 0)
    (h : wedge3 y z ≠ 0) : y 0 / y 1 ≠ z 0 / z 1 := by
  intro heq
  rw [div_eq_div_iff hy hz] at heq
  exact h (by unfold wedge3; linear_combination heq)

end BinaryFormVanishing

open BinaryFormVanishing in
theorem binary_form_vanishing : BinaryFormVanishing := by
  intro F _ n D hD x hx hz
  classical
  refine eq_zero_of_binary_coeffs_eq_zero hD ?_
  set s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => x k 1 ≠ 0) with hs
  have hinj : Set.InjOn (fun k => x k 0 / x k 1) s := by
    intro j hj k hk hjk
    by_contra hNonzero
    exact ratios_ne_of_det_ne_zero (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 (hx j k hNonzero) hjk
  have heval : ∀ k ∈ s, (binaryCoeffPolynomial D n (n + 1)).eval (x k 0 / x k 1) = 0 := by
    intro k hk
    have hkProp := (Finset.mem_filter.mp hk).2
    have := hz k
    rw [eval_eq_pow_mul_dehomogenize hD _ hkProp] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hkProp)
  by_cases hinf : ∃ k, x k 1 = 0
  · obtain ⟨k₀, hk₀⟩ := hinf
    have hNonzeroCoords : ∀ j, j ≠ k₀ → x k₀ 0 ≠ 0 ∧ x j 1 ≠ 0 := by
      intro j hj
      have h := hx k₀ j (Ne.symm hj)
      simp only [wedge3, hk₀, zero_mul, sub_zero] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hlast : binaryCoeff2 D n n = 0 := by
      have h := hz k₀
      rw [eval_eq_sum_binaryCoeff hD, Fin.sum_univ_castSucc] at h
      have hCoeffZero : ∀ i : Fin n, binaryCoeff2 D n (Fin.castSucc i) *
          (x k₀ 0 ^ ((Fin.castSucc i : Fin (n + 1)) : ℕ) * x k₀ 1 ^ (n - (Fin.castSucc i : Fin (n + 1)))) = 0 := by
        intro i
        rw [hk₀, zero_pow (by simp; omega), mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => hCoeffZero i), zero_add] at h
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using h
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨j, hj⟩ := exists_ne k₀
        have : x k₀ 0 ≠ 0 := (hNonzeroCoords j hj).1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ this)
    have hEvalZero92 : binaryCoeffPolynomial D n n = 0 := by
      rw [← dehomogenize_drop_zero_top_coeff hlast]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [dehomogenize_drop_zero_top_coeff hlast]
      refine (Polynomial.degree_sum_fin_lt _).trans_le ?_
      have hcard : (Finset.univ.erase k₀).card ≤ s.card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hNonzeroCoords j (Finset.ne_of_mem_erase hj)).2⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.val_castSucc, ← coeff_binaryCoeffPolynomial D n n i', hEvalZero92, Polynomial.coeff_zero]
    · simpa using hlast
  · push Not at hinf
    have hUniv2 : s = Finset.univ := Finset.filter_true_of_mem fun k _ => hinf k
    have hEvalZero92 : binaryCoeffPolynomial D n (n + 1) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [hUniv2, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_sum_fin_lt _
    intro i
    rw [← coeff_binaryCoeffPolynomial D n (n + 1) i, hEvalZero92, Polynomial.coeff_zero]

end ArithmeticCore.UniformDegreeBound2
