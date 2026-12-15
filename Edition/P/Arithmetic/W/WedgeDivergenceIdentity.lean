/- Reading edition
Expands derivation determinants as permutation sums, uses commuting dual derivations, and
proves that the divergence of wedge evaluations equals the diagonal determinant sum.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace wedge_divergence_identity

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem derivation_prod_eq_sum_prod_ite {ι : Type} [DecidableEq ι] (E : Derivation L K K) (s : Finset ι) (f : ι → K) :
    E (∏ i ∈ s, f i) = ∑ k ∈ s, ∏ i ∈ s, if i = k then E (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, smul_eq_mul,
      smul_eq_mul, Finset.prod_insert ha, ite_eq_left_of_eq_true _ _ (eq_self a), Finset.mul_sum]
    have h1 : ∏ i ∈ s, (if i = a then E (f i) else f i) = ∏ i ∈ s, f i :=
      Finset.prod_congr rfl fun i hi =>
        ite_eq_right_of_eq_false _ _ (eq_false (by rintro rfl; exact ha hi))
    have h2 : ∀ k ∈ s, ∏ i ∈ insert a s, (if i = k then E (f i) else f i) =
        f a * ∏ i ∈ s, (if i = k then E (f i) else f i) := fun k hk => by
      rw [Finset.prod_insert ha,
        ite_eq_right_of_eq_false _ _ (eq_false (by rintro rfl; exact ha hk))]
    rw [h1, Finset.sum_congr rfl h2]
    ring

theorem dual_derivations_commute {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D z)
    (a b : Fin n) (w : K) : D a (D b w) = D b (D a w) := by
  have hz : ∀ i, ⁅D a, D b⁆ (z i) = 0 := fun i => by
    rw [Derivation.commutator_apply, h.1, h.1]
    split_ifs <;> simp
  have key := congrArg (⁅D a, D b⁆).liftKaehlerDifferential (h.2 w)
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at key
  simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hz, smul_zero,
    Finset.sum_const_zero] at key
  rw [← sub_eq_zero, ← Derivation.commutator_apply, key]

def P {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (y : Fin p → K) (σ : Equiv.Perm (Fin (p + 1))) :
    K :=
  ∏ i : Fin p, D (σ i.succ) (y i)

theorem det_cons_eq_sum_permutations {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    jacobianDet7 D (Fin.cons r y) = ∑ σ, ((Equiv.Perm.sign σ : ℤ) • (D (σ 0) r * P D y σ)) := by
  unfold jacobianDet7
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Fin.prod_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, P]

theorem sum_signed_derivative_products_eq_zero {p : ℕ} {D : Fin (p + 1) → Derivation L K K} {z : Fin (p + 1) → K} (h : IsDualDifferentialBasis D z)
    (y : Fin p → K) : ∑ σ, ((Equiv.Perm.sign σ : ℤ) • D (σ 0) (P D y σ)) = 0 := by
  simp only [P, derivation_prod_eq_sum_prod_ite, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hZeroNeSucc : (0 : Fin (p + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  refine Finset.sum_ninvolution (fun σ => σ * Equiv.swap 0 k.succ) (fun σ => ?_) (fun σ _ => ?_)
    (fun σ => Finset.mem_univ _) (fun σ => by simp [mul_assoc])
  · have hq : (∏ i : Fin p, if i = k then D ((σ * Equiv.swap 0 k.succ) 0)
          (D ((σ * Equiv.swap 0 k.succ) i.succ) (y i))
        else D ((σ * Equiv.swap 0 k.succ) i.succ) (y i)) =
        ∏ i : Fin p, if i = k then D (σ 0) (D (σ i.succ) (y i)) else D (σ i.succ) (y i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik
        simp only [ite_true, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact dual_derivations_commute h _ _ _
      · have h1 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have h2 : i.succ ≠ k.succ := fun e => hik (Fin.succ_inj.mp e)
        simp only [hik, ite_false, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hZeroNeSucc]
    simp
  · intro he
    have := congrArg (fun τ : Equiv.Perm (Fin (p + 1)) => τ 0) he
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    exact hZeroNeSucc (σ.injective this).symm

theorem sum_derivation_mul_det_eq_det_cons {p : ℕ} {D : Fin (p + 1) → Derivation L K K} {z : Fin (p + 1) → K} (h : IsDualDifferentialBasis D z)
    (c : K) (y : Fin p → K) :
    ∑ l, D l (c * jacobianDet7 D (Fin.cons (z l) y)) = jacobianDet7 D (Fin.cons c y) := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ l, D l (jacobianDet7 D (Fin.cons (z l) y)) = 0 := by
    simp only [det_cons_eq_sum_permutations, h.1, ite_mul, one_mul, zero_mul, smul_ite, smul_zero, map_sum]
    simp only [apply_ite (D _), map_zero, map_zsmul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sum_signed_derivative_products_eq_zero h y
  have hA : ∑ l, jacobianDet7 D (Fin.cons (z l) y) * D l c = jacobianDet7 D (Fin.cons c y) := by
    simp only [det_cons_eq_sum_permutations, h.1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ 0)]
    · simp only [ite_true, one_mul, zsmul_eq_mul]
      ring
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  rw [hB, mul_zero, zero_add, hA]

end wedge_divergence_identity

theorem wedge_divergence_identity : wedgeDivergenceIdentity := by
  intro L K _ _ _ p t D z c y h
  simp only [wedgeEvaluation, wedgeDerivativeEvaluation, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => wedge_divergence_identity.sum_derivation_mul_det_eq_det_cons h (c a) (y a)

end ArithmeticCore.imports
