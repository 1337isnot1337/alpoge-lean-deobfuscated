/- Reading edition
Computes a product of linear factors as a signed factorial, builds a left inverse of the
Vandermonde matrix of an arithmetic progression up to an explicit scalar, and bounds that
scalar's p-adic valuation.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.SlopeEstimates
open Polynomial

theorem prod_range_sub_eq_factorial_mul (j m : ℕ) :
    ∏ l ∈ Finset.range (j + m + 1), (if l = j then (1 : ℤ) else (j : ℤ) - l) =
      (j.factorial : ℤ) * ((-1) ^ m * (m.factorial : ℤ)) := by
  rw [show j + m + 1 = j + (m + 1) by ring, Finset.prod_range_add, Finset.prod_range_succ']
  have h1 : ∏ x ∈ Finset.range j, (if x = j then (1 : ℤ) else (j : ℤ) - x) = (j.factorial : ℤ) := by
    rw [Finset.prod_congr rfl (g := fun x => (((j - 1 - x : ℕ) : ℤ) + 1))]
    · rw [Finset.prod_range_reflect (fun x => ((x : ℤ) + 1)) j]
      exact_mod_cast Finset.prod_range_add_one_eq_factorial j
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [ite_eq_right (by omega)]
      push_cast [show x ≤ j - 1 by omega, show 1 ≤ j by omega]
      ring
  have h2 : ∏ x ∈ Finset.range m,
      (if j + (x + 1) = j then (1 : ℤ) else (j : ℤ) - ((j + (x + 1) : ℕ) : ℤ)) =
        (-1) ^ m * (m.factorial : ℤ) := by
    have hx : ∀ x ∈ Finset.range m,
        (if j + (x + 1) = j then (1 : ℤ) else (j : ℤ) - ((j + (x + 1) : ℕ) : ℤ)) =
          (-1 : ℤ) * ((x : ℤ) + 1) := by
      intro x _
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    rw [Finset.prod_congr rfl hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  rw [h1, h2]
  simp

theorem exists_left_inverse_smul_vandermonde (v : ℤ) {P : ℕ} (hP : 0 < P) (J : ℕ) :
    ∃ L : Matrix (Fin J) (Fin J) ℤ, L * progressionEvalMatrix v P J J = ((interpolationDenominator P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ) := by
  rcases J with _ | n
  · exact ⟨1, Subsingleton.elim _ _⟩
  classical
  let u : Fin (n + 1) → ℤ := fun l => v + (P : ℤ) * (l : ℕ)
  let q : Fin (n + 1) → ℤ[X] := fun j => ∏ l ∈ Finset.univ.erase j, (X - C (u l))
  let d : Fin (n + 1) → ℤ := fun j => (-1) ^ (n - (j : ℕ)) * ((n.choose j : ℕ) : ℤ)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => d j * (q j).coeff i
  have hc0 : ((interpolationDenominator P (n + 1) : ℕ) : ℤ) ≠ 0 := by
    have : interpolationDenominator P (n + 1) ≠ 0 := by
      unfold interpolationDenominator
      exact mul_ne_zero (pow_ne_zero _ hP.ne') (Nat.factorial_ne_zero _)
    exact_mod_cast this
  suffices hMulMEqSmulOne : progressionEvalMatrix v P (n + 1) (n + 1) * M = ((interpolationDenominator P (n + 1) : ℕ) : ℤ) • 1 by
    refine ⟨M, ?_⟩
    have hDetNeZero : M.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hMulMEqSmulOne
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h1
      exact pow_ne_zero _ hc0 h1.symm
    have key : (M * progressionEvalMatrix v P (n + 1) (n + 1) - ((interpolationDenominator P (n + 1) : ℕ) : ℤ) • 1) * M = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hMulMEqSmulOne, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sub_self]
    have hMulAdjugateEq := congrArg (fun X => X * M.adjugate) key
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.zero_mul, Matrix.mul_smul,
      Matrix.mul_one] at hMulAdjugateEq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hMulAdjugateEq).resolve_left hDetNeZero)
  ext k j
  have hNatDegreeQLtSucc : (q j).natDegree < n + 1 := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun l _ => natDegree_X_sub_C_le (u l))) ?_
    simp [Finset.card_erase_of_mem]
  have hsum : ∑ i : Fin (n + 1), d j * (q j).coeff i * u k ^ (i : ℕ) = d j * (q j).eval (u k) := by
    rw [eval_eq_sum_range' hNatDegreeQLtSucc, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => d j * ((q j).coeff i * u k ^ i))]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have heval : (q j).eval (u k) = ∏ l ∈ Finset.univ.erase j, (u k - u l) := by
    simp [q, eval_prod]
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [M, Matrix.of_apply]
  change ∑ i : Fin (n + 1), u k ^ (i : ℕ) * (d j * (q j).coeff i) = _
  rw [show ∑ i : Fin (n + 1), u k ^ (i : ℕ) * (d j * (q j).coeff i) = ∑ i : Fin (n + 1), d j * (q j).coeff i * u k ^ (i : ℕ) from
    Finset.sum_congr rfl (fun i _ => by ring), hsum, heval]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, mul_one]
    have hfac : ∏ l ∈ Finset.univ.erase j, (u j - u l) =
        (P : ℤ) ^ n * ∏ l ∈ Finset.univ.erase j, ((j : ℕ) - ((l : ℕ) : ℤ)) := by
      have hx : ∀ l ∈ Finset.univ.erase j, u j - u l = (P : ℤ) * ((j : ℕ) - ((l : ℕ) : ℤ)) := by
        intro l _
        simp only [u]
        ring
      rw [Finset.prod_congr rfl hx,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hProdDiffEq : ∏ l ∈ Finset.univ.erase j, ((j : ℕ) - ((l : ℕ) : ℤ)) =
        ((j : ℕ).factorial : ℤ) * ((-1) ^ (n - (j : ℕ)) * ((n - (j : ℕ)).factorial : ℤ)) := by
      have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
      rw [← prod_range_sub_eq_factorial_mul, show (j : ℕ) + (n - (j : ℕ)) + 1 = n + 1 by omega,
        ← Fin.prod_univ_eq_prod_range (fun l => if l = (j : ℕ) then (1 : ℤ) else (j : ℕ) - (l : ℤ)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      rw [ite_eq_right]
      intro h
      exact (Finset.mem_erase.mp hl).1 (Fin.ext h)
    rw [hfac, hProdDiffEq]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
    have hc : ((n.choose j : ℕ) : ℤ) * ((j : ℕ).factorial : ℤ) * ((n - (j : ℕ)).factorial : ℤ) =
        (n.factorial : ℤ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hs : ((-1 : ℤ) ^ (n - (j : ℕ))) * (-1) ^ (n - (j : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    simp only [d, interpolationDenominator, Nat.add_sub_cancel]
    push_cast
    linear_combination ((P : ℤ) ^ n * (n.choose j : ℤ) * ((j : ℕ).factorial : ℤ) *
      ((n - (j : ℕ)).factorial : ℤ)) * hs + (P : ℤ) ^ n * hc
  · rw [ite_eq_right (Ne.symm hjk), mul_zero]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := k) ?_ (sub_self _))
    exact Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ _⟩

theorem padicValNat_denom_le_two_mul {P : ℕ} (hP : P.Prime) (J : ℕ) :
    padicValNat P (interpolationDenominator P J) ≤ 2 * J ∧ padicValNat P (interpolationDenominator P 1) = 0 := by
  have := Fact.mk hP
  refine ⟨?_, by simp [interpolationDenominator]⟩
  have hfac : padicValNat P (J - 1).factorial ≤ J - 1 := by
    have h := sub_one_mul_padicValNat_factorial (p := P) (J - 1)
    have h2 : 1 ≤ P - 1 := by have := hP.two_le; omega
    have h3 : (P - 1) * padicValNat P (J - 1).factorial ≤ J - 1 := by rw [h]; omega
    nlinarith
  unfold interpolationDenominator
  rw [padicValNat.mul (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
  omega

end ZeroEstimates.Field.SlopeEstimates
