/- Reading edition
Combines determinant formulas for Kronecker products with maximum valuation estimates to
convert local product inequalities into inequalities between sums of heights.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
set_option autoImplicit false

namespace DerivationHeights.IsDeterministic
open Filter BoundContext ArithmeticBackground ENNReal Matrix BoundContext.InfiniteDepthScaling
noncomputable section

theorem det_tensor_pow_eq_prod_det_pow {R : Type} [CommRing R] {r : ℕ} : ∀ (m : ℕ) (A : Fin m → Matrix (Fin r) (Fin r) R),
    (of fun I J : Fin m → Fin r => ∏ l, A l (I l) (J l)).det ^ r = (∏ l, (A l).det) ^ r ^ m
  | 0, A => by simp [det_unique]
  | m + 1, A => by
    have e : (of fun I J : Fin (m + 1) → Fin r => ∏ l, A l (I l) (J l)).submatrix (Fin.consEquiv fun _ => Fin r)
        (Fin.consEquiv fun _ => Fin r) =
        kroneckerMap (· * ·) (A 0) (of fun I J : Fin m → Fin r => ∏ l, A l.succ (I l) (J l)) := by
      ext I J
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [← det_submatrix_equiv_self (Fin.consEquiv fun _ => Fin r), e, det_kronecker, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, det_tensor_pow_eq_prod_det_pow m fun l => A l.succ, ← mul_pow, ← pow_mul, Fin.prod_univ_succ, pow_succ]

theorem binary_choice_prod_sq {R : Type} [CommMonoid R] {m : ℕ} (d : Fin m → Fin 2 → R) :
    (∏ H : Fin m → Fin 2, ∏ l, d l (H l)) ^ 2 = (∏ l, ∏ h, d l h) ^ 2 ^ m := by
  have e : ∀ l h, d l h * d l (Fin.revPerm h) = ∏ h, d l h := fun l h => by
    rw [Fin.prod_univ_two]
    fin_cases h
    exacts [rfl, mul_comm _ _]
  rw [sq]
  nth_rewrite 2 [← (Equiv.piCongrRight fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin 2))).prod_comp]
  simp only [← Finset.prod_mul_distrib, Equiv.piCongrRight_apply, Pi.map_apply, e, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem max_valuation_tensor_mul (a : ι → Ω) (b : κ → Ω) : maxValuation2 O (fun p : ι × κ => a p.1 * b p.2) = maxValuation2 O a * maxValuation2 O b :=
  le_antisymm (Finset.sup_le fun p _ => (map_mul _ _ _).trans_le (mul_le_mul' (valuation_le_sup_valuation O a p.1) (valuation_le_sup_valuation O b p.2)))
    (map_sup_valuation_le O a (· * maxValuation2 O b) (zero_mul _) fun i => map_sup_valuation_le O b (O.valuation (a i) * ·) (mul_zero _) fun j =>
      (map_mul _ _ _).ge.trans (valuation_le_sup_valuation O (fun p : ι × κ => a p.1 * b p.2) (i, j)))
theorem valuation_det_le_prod_max [DecidableEq ι] (N : Matrix ι ι Ω) : O.valuation N.det ≤ ∏ i, maxValuation2 O (N i) := by
  rw [← det_transpose, det_apply']
  refine O.valuation.map_sum_le fun s _ => ?_
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O _))).trans
    (Finset.prod_le_prod' fun i _ => valuation_le_sup_valuation O (N i) (s i))

theorem valuation_det_mul_prod_det_le_prod_maxValuation {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (w : Fin m → Fin 2 × Fin r → Fin r → Ω) :
    O.valuation ((C.det ^ 2 ^ m) ^ (2 * r)) * (∏ l, O.valuation (∏ h : Fin 2, (of fun i => w l (h, i)).det)) ^ (2 * r) ^ m ≤
      (∏ i : Fin m → Fin 2 × Fin r, maxValuation2 O (C *ᵥ fun J => ∏ l, w l (i l) (J l))) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← binary_choice_prod_sq, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (det_tensor_pow_eq_prod_det_pow m fun l => of fun i => w l (H l, i)).symm)
  rw [← map_prod, ← map_pow, e, ← map_mul, ← mul_pow, map_pow]
  refine pow_le_pow_left' ?_ _
  rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.prod_comp, Fintype.prod_prod_type,
    show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_le_prod' fun H _ => ?_
  rw [mul_comm, ← det_transpose C, ← det_mul]
  refine (valuation_det_le_prod_max O _).trans_eq (Finset.prod_congr rfl fun I _ => congrArg (maxValuation2 O) (funext fun K => ?_))
  simp [mul_apply, mulVec, dotProduct, mul_comm]
end

variable (σ : InfiniteDepthScaling) {ι κ ι' κ' : Type} [Fintype κ] [Fintype κ']
theorem exists_product_vector (a : ι → κ → σ.Q) (h : ∀ i, a i ≠ 0) (s : Finset ι) : ∃ (T : Type) (_ : Fintype T) (c : T → σ.Q), c ≠ 0 ∧
    σ.indicatorWeight c = ∑ i ∈ s, σ.indicatorWeight (a i) ∧ ∀ O, maxValuation2 O c = ∏ i ∈ s, maxValuation2 O (a i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun e => one_ne_zero (congrFun e ()), σ.ultralimit_height_const 1, fun O => by simp [maxValuation2]⟩
  | cons i s hi ih =>
    obtain ⟨T, _, c, c0, c1, c2⟩ := ih
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h i)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 c0
    exact ⟨κ × T, inferInstance, fun p => a i p.1 * c p.2, fun e => mul_ne_zero hj ht (congrFun e (j, t)),
      by rw [σ.ultralimit_height_outer_mul (h i) c0, c1, Finset.sum_cons], fun O => by rw [max_valuation_tensor_mul, c2, Finset.prod_cons]⟩
theorem sum_height_le_of_prod_valuation_le [Fintype ι] [Fintype ι'] (a : ι → κ → σ.Q) (b : ι' → κ' → σ.Q) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (p q : ℕ)
    {g : σ.Q} (hg : g ≠ 0) (h : ∀ O : ValuationSubring σ.Q, Over Qbar O →
      O.valuation g * (∏ i, maxValuation2 O (a i)) ^ p ≤ (∏ i, maxValuation2 O (b i)) ^ q) : p * ∑ i, σ.indicatorWeight (a i) ≤ q * ∑ i, σ.indicatorWeight (b i) := by
  obtain ⟨T, _, c, c0, c1, c2⟩ := exists_product_vector σ a ha Finset.univ
  obtain ⟨T', _, d, -, d1, d2⟩ := exists_product_vector σ b hb Finset.univ
  rw [← c1, ← d1]
  exact σ.mul_height_le_of_valuation_bound2 c d c0 p q hg fun O hO => by rw [c2, d2]; exact h O hO

theorem det : ImportedArithmeticInput := fun σ r m C w π Θ hC hw hΘ => by
  rcases eq_or_ne r 0 with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le bot_le
    rw [← σ.ultralimit_height_const (ι := Fin 2) 1]
    exact congrArg σ.indicatorWeight (funext fun h => by fin_cases h <;> simp)
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => (hw l p.1).1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  have key := sum_height_le_of_prod_valuation_le σ
    (fun l => ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det])
    (fun i : Fin m → Fin 2 × Fin r => C *ᵥ fun J => ∏ l, w l (i l) (J l))
    (fun l e => (Finset.prod_ne_zero_iff (s := Finset.univ)).2 (fun h _ => (hw l h).1) (congrFun e 0))
    (fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
      (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l)))
    ((2 * r) ^ m) (2 * r) (pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)) fun O _ => by
      have : ∀ l, ∃ ρ : Equiv.Perm (Fin 2 × Fin r),
          maxValuation2 O ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] =
            O.valuation (∏ h : Fin 2, (of fun i => w l (ρ (h, i))).det) := fun l => by
        obtain ⟨a, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun a => O.valuation
          (![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] a)
        fin_cases a
        exacts [⟨1, e⟩, ⟨π l, e⟩]
      choose ρ hρ using this
      rw [Finset.prod_congr rfl fun l _ => hρ l, ← (Equiv.piCongrRight ρ).prod_comp]
      exact valuation_det_mul_prod_det_le_prod_maxValuation O C fun l p => w l (ρ l p)
  have n0 : (((2 * r) ^ m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero two_ne_zero hr))
  refine (ENNReal.mul_le_mul_iff_right n0 (natCast_ne_top _)).1 (key.trans ?_)
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ Θ fun i _ => hΘ i) _).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end
end DerivationHeights.IsDeterministic
