/- Reading edition
Proves that only finitely many families of integer vectors, shifted by rational
characteristics, have a prescribed rational Gram matrix, by bounding each coordinate
through the matrix trace.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

private lemma gram_diag_eq_sum_sq {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (j : Fin g) :
    quadraticExponent n j j = ∑ s, slotShiftedVector n s j ^ 2 := by
  simp [quadraticExponent, Matrix.sum_apply, sq]

private lemma shifted_coord_sq_le_trace {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    slotShiftedVector n s j ^ 2 ≤ ∑ i, quadraticExponent n i i := by
  have diag_nonneg : ∀ i, 0 ≤ quadraticExponent n i i := fun i => by
    rw [gram_diag_eq_sum_sq]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc slotShiftedVector n s j ^ 2 ≤ ∑ t, slotShiftedVector n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => slotShiftedVector n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = quadraticExponent n j j := (gram_diag_eq_sum_sq n j).symm
    _ ≤ ∑ i, quadraticExponent n i i :=
        Finset.single_le_sum (f := fun i => quadraticExponent n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma abs_le_max_one_of_sq_le {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma abs_lattice_coord_le_abs_shift_add_one {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ} (hM : 0 < M)
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |slotShiftedVector n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((slotCharacteristic s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have hDivLtOne : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((slotCharacteristic s).1 j).isLt
  have hu : slotShiftedVector n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (slotShiftedVector n s j)
    linarith
  · have := le_abs_self (slotShiftedVector n s j)
    linarith

theorem gram_fiber_finite : exponent_fibers_finite g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : MonomialSlot m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : quadraticExponent n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : slotShiftedVector n s j ^ 2 ≤ T := by
    have := shifted_coord_sq_le_trace n s j
    rwa [hn] at this
  have h1 := abs_le_max_one_of_sq_le hsq
  have h2 := abs_lattice_coord_le_abs_shift_add_one hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end ArithmeticCore.AbelianHeights2
