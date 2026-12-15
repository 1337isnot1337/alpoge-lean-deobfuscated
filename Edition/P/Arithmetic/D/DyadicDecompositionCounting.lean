/- Reading edition
Locates a value in a dyadic interval, bounds a finite set's size by summing counts over
dyadic shells of a function, and chooses a number of shells growing linearly in y.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace QuadraticIrrationalStrip
open MvPolynomial

theorem exists_dyadic_index {σ₀ : ℝ} (J : ℕ) {x : ℝ} (hlo : σ₀ ≤ x) (hhi : x < σ₀ * 2 ^ (J + 1)) :
    ∃ j < J + 1, σ₀ * 2 ^ j ≤ x ∧ x ≤ 2 * (σ₀ * 2 ^ j) := by
  induction J with
  | zero =>
    have h : σ₀ * 2 ^ (0 + 1) = 2 * (σ₀ * 2 ^ 0) := by ring
    exact ⟨0, Nat.one_pos, by simpa using hlo, by linarith⟩
  | succ J ih =>
    by_cases h : x < σ₀ * 2 ^ (J + 1)
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, by omega, h₁, h₂⟩
    · refine ⟨J + 1, by omega, not_lt.1 h, ?_⟩
      have : σ₀ * 2 ^ (J + 1 + 1) = 2 * (σ₀ * 2 ^ (J + 1)) := by ring
      linarith

theorem card_le_dyadic_decomposition (T : Finset (ℤ × ℤ)) (φ : ℤ × ℤ → ℝ) (σ₀ Q₀ Q : ℝ) (J : ℕ) (hSigmaZero : 0 < σ₀)
    (hmax : ∀ z ∈ T, |φ z| < σ₀ * 2 ^ (J + 1))
    (h₀ : ((T.filter fun z => |φ z| < σ₀).card : ℝ) ≤ Q₀)
    (h₁ : ∀ σ : ℝ, σ₀ ≤ σ → ((T.filter fun z => σ ≤ φ z ∧ φ z ≤ 2 * σ).card : ℝ) ≤ Q ∧
      ((T.filter fun z => σ ≤ -φ z ∧ -φ z ≤ 2 * σ).card : ℝ) ≤ Q) :
    (T.card : ℝ) ≤ Q₀ + 2 * (J + 1) * Q := by
  classical
  have hQ : 0 ≤ Q := le_trans (Nat.cast_nonneg _) (h₁ σ₀ le_rfl).1
  have hsub : T ⊆ (T.filter fun z => |φ z| < σ₀) ∪ (Finset.range (J + 1)).biUnion (fun j =>
      (T.filter fun z => σ₀ * 2 ^ j ≤ φ z ∧ φ z ≤ 2 * (σ₀ * 2 ^ j)) ∪
      (T.filter fun z => σ₀ * 2 ^ j ≤ -φ z ∧ -φ z ≤ 2 * (σ₀ * 2 ^ j))) := by
    intro z hz
    by_cases hlt : |φ z| < σ₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hlt⟩)
    · obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_index J (not_lt.1 hlt) (hmax z hz)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩)
      rcases le_total 0 (φ z) with h | h
      · rw [abs_of_nonneg h] at hlo hhi
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hlo, hhi⟩)
      · rw [abs_of_nonpos h] at hlo hhi
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hz, hlo, hhi⟩)
  have hEstimate20 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_union_le _ _)) _))
  have hj : ∀ j ∈ Finset.range (J + 1),
      (((T.filter fun z => σ₀ * 2 ^ j ≤ φ z ∧ φ z ≤ 2 * (σ₀ * 2 ^ j)).card +
        (T.filter fun z => σ₀ * 2 ^ j ≤ -φ z ∧ -φ z ≤ 2 * (σ₀ * 2 ^ j)).card : ℕ) : ℝ) ≤ 2 * Q := by
    intro j _
    have hσ : σ₀ ≤ σ₀ * 2 ^ j := le_mul_of_one_le_right hSigmaZero.le (one_le_pow₀ (by norm_num))
    obtain ⟨hp, hn⟩ := h₁ _ hσ
    push_cast
    linarith
  have hcast : (T.card : ℝ) ≤ ((T.filter fun z => |φ z| < σ₀).card : ℝ) +
      ∑ j ∈ Finset.range (J + 1),
        (((T.filter fun z => σ₀ * 2 ^ j ≤ φ z ∧ φ z ≤ 2 * (σ₀ * 2 ^ j)).card +
          (T.filter fun z => σ₀ * 2 ^ j ≤ -φ z ∧ -φ z ≤ 2 * (σ₀ * 2 ^ j)).card : ℕ) : ℝ) := by
    exact_mod_cast hEstimate20
  calc (T.card : ℝ) ≤ Q₀ + ∑ _j ∈ Finset.range (J + 1), 2 * Q :=
        hcast.trans (add_le_add h₀ (Finset.sum_le_sum hj))
    _ = Q₀ + 2 * (J + 1) * Q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem exists_dyadic_depth_linear (A : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    ∃ J : ℕ, A * y ^ n < 2 ^ (J + 1) ∧ (J : ℝ) + 1 ≤ C * y := by
  refine ⟨2 * n + ⌈A⌉₊ + 1, fun y hy => ⟨n * ⌈y⌉₊ + ⌈A⌉₊, ?_, ?_⟩⟩
  · have hy0 : 0 < y := by linarith
    have hyAux3 : 0 < y ^ n := pow_pos hy0 n
    have hPowBound8 : y ^ n ≤ (2 : ℝ) ^ (n * ⌈y⌉₊) := by
      rw [pow_mul']
      refine pow_le_pow_left₀ hy0.le ?_ n
      have h₁ : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
      have h₂ : ((⌈y⌉₊ : ℕ) : ℝ) < ((2 ^ ⌈y⌉₊ : ℕ) : ℝ) := by exact_mod_cast (⌈y⌉₊).lt_two_pow_self
      push_cast at h₂
      linarith
    have hA : A < (2 : ℝ) ^ ⌈A⌉₊ := by
      have h₁ : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
      have h₂ : ((⌈A⌉₊ : ℕ) : ℝ) < ((2 ^ ⌈A⌉₊ : ℕ) : ℝ) := by exact_mod_cast (⌈A⌉₊).lt_two_pow_self
      push_cast at h₂
      linarith
    have hsplit : (2 : ℝ) ^ (n * ⌈y⌉₊ + ⌈A⌉₊ + 1) = 2 * ((2 : ℝ) ^ (n * ⌈y⌉₊) * 2 ^ ⌈A⌉₊) := by
      rw [pow_succ, pow_add]
      ring
    have hP : 0 < (2 : ℝ) ^ (n * ⌈y⌉₊) := by positivity
    have hQ : 0 < (2 : ℝ) ^ ⌈A⌉₊ := by positivity
    rw [hsplit]
    rcases le_or_gt A 0 with hNonneg | hNonneg
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hNonneg hyAux3.le, mul_pos hP hQ]
    · nlinarith [mul_le_mul_of_nonneg_left hPowBound8 hNonneg.le, mul_lt_mul_of_pos_left hA hP, mul_pos hP hQ]
  · have h₁ : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hc : (0 : ℝ) ≤ ⌈A⌉₊ := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₁.le hn, mul_le_mul_of_nonneg_left hy hn,
      mul_le_mul_of_nonneg_left hy hc]

end QuadraticIrrationalStrip
end ArithmeticCore.Deduction2.BinaryValues2
