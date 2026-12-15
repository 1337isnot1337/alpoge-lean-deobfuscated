import P.Arithmetic.L.LinearFactorNewtonIdentities

open Polynomial Finset ArithmeticCore.FrobeniusProjectiveFiltration

namespace PowerSumRoots

variable {ι : Type*} [Fintype ι] (z : ι → ℂ)

/-- The coefficient of `X ^ (n - k)` in `∏ (X - z a)`, where `n` is the number of roots. -/
noncomputable def coefficient (k : ℕ) : ℂ :=
  (∏ a, (X - C (z a))).coeff (Fintype.card ι - k)

theorem coefficient_zero : coefficient z 0 = 1 := by
  have monic : (∏ a, (X - C (z a))).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  simpa [coefficient] using monic.coeff_natDegree

-- Project 02 · P.M53704 · lines 13–44 · adapted
-- Newton's identity expresses `k * coefficient k` as a sum of `k` terms.
-- Induction bounds each of them by `δ * M ^ (k - 1)`, so the factor `k` cancels.
theorem coefficient_le {M δ : ℝ} (nonneg : 0 ≤ δ) (small : δ ≤ M)
    (sums : ∀ j < Fintype.card ι, ‖∑ a, z a ^ (j + 1)‖ ≤ δ * M ^ j) (k : ℕ)
    (hk : k < Fintype.card ι) : ‖coefficient z (k + 1)‖ ≤ δ * M ^ k := by
  have hM : 0 ≤ M := nonneg.trans small
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have newton := newton_identity_prod_linear_factors z (j := k + 1) hk
    have term : ∀ i ∈ range (k + 1),
        ‖coefficient z i * ∑ a, z a ^ (k + 1 - i)‖ ≤ δ * M ^ k := by
      intro i hi
      have hi := mem_range.mp hi
      have sum := sums (k - i) (by omega)
      rw [show k - i + 1 = k + 1 - i by omega] at sum
      rw [norm_mul]
      rcases i with _ | i
      · simpa [coefficient_zero] using sum
      calc ‖coefficient z (i + 1)‖ * ‖∑ a, z a ^ (k + 1 - (i + 1))‖
          ≤ (δ * M ^ i) * (δ * M ^ (k - (i + 1))) :=
            mul_le_mul (ih i (by omega) (by omega)) sum (norm_nonneg _) (by positivity)
        _ ≤ (δ * M ^ i) * (M * M ^ (k - (i + 1))) := by gcongr
        _ = δ * M ^ k := by
            rw [mul_assoc, ← pow_succ', ← pow_add]
            congr 2
            omega
    have total : ((k + 1 : ℕ) : ℝ) * ‖coefficient z (k + 1)‖ ≤ (k + 1 : ℕ) * (δ * M ^ k) := by
      calc ((k + 1 : ℕ) : ℝ) * ‖coefficient z (k + 1)‖
          = ‖-((k + 1 : ℕ) : ℂ) * coefficient z (k + 1)‖ := by
            rw [norm_mul, norm_neg, Complex.norm_natCast]
        _ = ‖∑ i ∈ range (k + 1), coefficient z i * ∑ a, z a ^ (k + 1 - i)‖ :=
            congrArg _ newton.symm
        _ ≤ _ := by simpa using norm_sum_le_of_le _ term
    exact le_of_mul_le_mul_left total (by positivity)

-- Project 02 · P.M53704 · lines 63–73 · adapted
-- A root's leading power is at most the sum of the lower terms.
theorem leading_le (a : ι) : ‖z a‖ ^ Fintype.card ι ≤
    ∑ k ∈ range (Fintype.card ι),
      ‖coefficient z (k + 1)‖ * ‖z a‖ ^ (Fintype.card ι - 1 - k) := by
  have root : (∏ b, (X - C (z b))).eval (z a) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ a) (by simp)
  have top : (∏ b, (X - C (z b))).coeff (Fintype.card ι) = 1 := coefficient_zero z
  rw [eval_eq_sum_range, natDegree_finsetProd_X_sub_C_eq_card, card_univ, sum_range_succ,
    top, one_mul, ← sum_range_reflect] at root
  rw [← norm_pow, eq_neg_of_add_eq_zero_right root, norm_neg]
  refine norm_sum_le_of_le _ fun k hk => ?_
  rw [norm_mul, norm_pow, coefficient, show Fintype.card ι - (k + 1) = Fintype.card ι - 1 - k by omega]

-- Project 02 · P.M53704 · lines 46–93 · adapted
-- The root `z a` need not be the largest. The constant is the number of roots.
theorem relative_bound (a : ι) {δ : ℝ}
    (sums : ∀ j < Fintype.card ι, ‖∑ b, z b ^ (j + 1)‖ ≤ δ * ‖z a‖ ^ j) :
    ‖z a‖ ≤ Fintype.card ι * δ := by
  have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  have one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast pos
  have nonneg : 0 ≤ δ := (norm_nonneg _).trans (by simpa using sums 0 pos)
  rcases le_or_gt ‖z a‖ δ with large | small
  · exact large.trans (le_mul_of_one_le_left nonneg one)
  have power : ‖z a‖ ^ (Fintype.card ι - 1) * ‖z a‖ ≤
      ‖z a‖ ^ (Fintype.card ι - 1) * (Fintype.card ι * δ) := by
    calc ‖z a‖ ^ (Fintype.card ι - 1) * ‖z a‖ = ‖z a‖ ^ Fintype.card ι := by
          rw [← pow_succ, Nat.sub_add_cancel pos]
      _ ≤ _ := leading_le z a
      _ ≤ ∑ _k ∈ range (Fintype.card ι), δ * ‖z a‖ ^ (Fintype.card ι - 1) := by
          refine sum_le_sum fun k hk => ?_
          have hk := mem_range.mp hk
          calc _ ≤ δ * ‖z a‖ ^ k * ‖z a‖ ^ (Fintype.card ι - 1 - k) := by
                gcongr
                exact coefficient_le z nonneg small.le sums k hk
            _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  exact le_of_mul_le_mul_left power (pow_pos (nonneg.trans_lt small) _)

-- If `2 * B ≤ r`, the lower terms `B r^(n-1) + ⋯ + B^n` leave at least `B^n` below `r^n`.
theorem geometric_gap {B r : ℝ} (hB : 0 ≤ B) (far : 2 * B ≤ r) (n : ℕ) :
    ∑ k ∈ range n, B ^ (k + 1) * r ^ (n - 1 - k) + B ^ n ≤ r ^ n := by
  have hr : 0 ≤ r := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have shift : ∑ k ∈ range n, B ^ (k + 1) * r ^ (n + 1 - 1 - k) =
        r * ∑ k ∈ range n, B ^ (k + 1) * r ^ (n - 1 - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [show n + 1 - 1 - k = n - 1 - k + 1 by have := mem_range.mp hk; omega, pow_succ]
      ring
    rw [sum_range_succ, shift, show n + 1 - 1 - n = 0 by omega]
    have step := mul_le_mul_of_nonneg_left ih hr
    have last := mul_le_mul_of_nonneg_right far (pow_nonneg hB n)
    rw [pow_succ' r, pow_succ' B]
    linarith

-- The case `δ = M = B` of the coefficient bound, followed by the geometric sum.
theorem geometric_bound (a : ι) {B : ℝ} (pos : 0 < B)
    (sums : ∀ j < Fintype.card ι, ‖∑ b, z b ^ (j + 1)‖ ≤ B ^ (j + 1)) : ‖z a‖ < 2 * B := by
  by_contra! far
  have coefficients : ∀ k < Fintype.card ι, ‖coefficient z (k + 1)‖ ≤ B ^ (k + 1) := by
    intro k hk
    rw [pow_succ']
    exact coefficient_le z pos.le le_rfl (fun j hj => pow_succ' B j ▸ sums j hj) k hk
  have gap := geometric_gap pos.le far (Fintype.card ι)
  have lower : ‖z a‖ ^ Fintype.card ι ≤
      ∑ k ∈ range (Fintype.card ι), B ^ (k + 1) * ‖z a‖ ^ (Fintype.card ι - 1 - k) :=
    (leading_le z a).trans <| sum_le_sum fun k hk => by
      gcongr
      exact coefficients k (mem_range.mp hk)
  linarith [pow_pos pos (Fintype.card ι)]

-- Project 02 · P.M53704 · lines 95–106 · adapted
-- If `z a` is outside the unit disk, a common bound is also a relative bound.
theorem common_bound (a : ι) {A : ℝ}
    (sums : ∀ j < Fintype.card ι, ‖∑ b, z b ^ (j + 1)‖ ≤ A) :
    ‖z a‖ ≤ max 1 (Fintype.card ι * A) := by
  rcases le_or_gt ‖z a‖ 1 with inside | outside
  · exact inside.trans (le_max_left _ _)
  have nonneg : 0 ≤ A := (norm_nonneg _).trans (sums 0 (Fintype.card_pos_iff.mpr ⟨a⟩))
  refine (relative_bound z a fun j hj => ?_).trans (le_max_right _ _)
  exact (sums j hj).trans (le_mul_of_one_le_right nonneg (one_le_pow₀ outside.le))

-- A common bound also gives a constant that does not involve `n`.
theorem uniform_bound (a : ι) {A : ℝ}
    (sums : ∀ j < Fintype.card ι, ‖∑ b, z b ^ (j + 1)‖ ≤ A) : ‖z a‖ < 2 * max 1 A :=
  geometric_bound z a (lt_of_lt_of_le one_pos (le_max_left 1 A)) fun j hj =>
    (sums j hj).trans <| (le_max_right 1 A).trans <|
      le_self_pow₀ (le_max_left 1 A) (Nat.succ_ne_zero j)

end PowerSumRoots
