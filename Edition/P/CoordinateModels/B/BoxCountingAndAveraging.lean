/- Reading edition
Proves bounds for perturbed powers such as (1+x)ⁿ, counts lattice boxes from ceiling
intervals with matching upper and lower estimates, and gives an averaging lemma locating
an index with near-average mass and small error.
-/

module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging

theorem one_add_pow_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    push_cast at h ⊢
    have h' : 2 * n * x ≤ 1 := by nlinarith
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (ih h') (by linarith : (0 : ℝ) ≤ 1 + x),
      mul_le_mul_of_nonneg_right h' hx]

theorem add_pow_le_of_small {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ)
    (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n := by
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := by gcongr; linarith
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ _ := by gcongr; exact one_add_pow_le_one_add_two_mul hε      n hn

theorem one_sub_mul_pow_le_sub_pow {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n := by
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) n
  simp only [mul_neg, ← sub_eq_add_neg] at h3
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by gcongr
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n

section Cells
variable {B : Type} [Fintype B] [DecidableEq B]

def gradedFamily (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊

variable {q : B → ℝ} {a Δ : ℝ}

theorem quotient_mem_graded_family_iff (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ gradedFamily q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  have hQNonneg2 : ∀ β, 0 < q β := fun β => by linarith [hq β]
  simp [gradedFamily, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hQNonneg2]

theorem abs_card_ico_ceil_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith : x ≤ x + y)), abs_le]
  have := Nat.ceil_lt_add_one hx
  have := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith [Nat.le_ceil x, Nat.le_ceil (x + y)]

theorem card_box_le (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((gradedFamily q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  have hQNonneg2 : ∀ β, 0 ≤ q β := fun β => by linarith [hq β]
  rw [gradedFamily, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const (Δ + 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => ?_
  have := (abs_le.1 (abs_card_ico_ceil_sub_le (mul_nonneg ha (hQNonneg2 β)) (mul_nonneg hΔ (hQNonneg2 β)))).2
  rw [← add_mul] at this
  nlinarith [hq β]

theorem le_card_box (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((gradedFamily q a Δ).card : ℝ) := by
  have hQNonneg2 : ∀ β, 0 ≤ q β := fun β => by linarith [hq β]
  rw [gradedFamily, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const (Δ - 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (hQNonneg2 β) (by linarith)) fun β _ => ?_
  have := (abs_le.1 (abs_card_ico_ceil_sub_le (mul_nonneg ha (hQNonneg2 β))
    (mul_nonneg (by linarith) (hQNonneg2 β)))).1
  rw [← add_mul] at this
  nlinarith [hq β]
end Cells

section SumBounds
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}

end SumBounds

theorem exists_close_with_small_error {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V)
    (hr : 0 < r)
    (hη : 0 ≤ η) (hEtaLe6 : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardUpper2 : T₁.card ≤ (1 + η) * V) (hCardLower3 : (1 - η) * V ≤ T₂.card)
    (hSumLower4 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumUpper2 : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSmall15 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hEtaRNonneg : 0 ≤ η * r := mul_nonneg hη hr.le
  have hT₂ : T₂.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < T₂.card := by nlinarith
    exact_mod_cast this
  obtain ⟨t', htMem5, ht'⟩ := Finset.exists_le_of_sum_le hT₂ (f := m)
    (g := fun _ => (1 + 4 * η) * r) (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hCardLower3 (by positivity : 0 ≤ (1 + 4 * η) * r),
        mul_nonneg (mul_nonneg (mul_nonneg hV.le hr.le) hη) (by linarith : (0 : ℝ) ≤ 2 - 4 * η)])
  obtain ⟨t, htT, ht⟩ := Finset.exists_le_of_sum_le ne (f := fun _ => ε * (1 - 3 * η) * r)
    (g := fun t => ε * m t - k t) (by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : 0 ≤ ε * (1 - 3 * η) * r := mul_nonneg (mul_nonneg hε.le (by linarith)) hr.le
      nlinarith [mul_le_mul_of_nonneg_right hCardUpper2 h0, mul_le_mul_of_nonneg_left hSumLower4 hε.le,
        mul_nonneg (mul_nonneg (mul_nonneg hε.le hV.le) hr.le) (mul_self_nonneg η)])
  have ht : ε * (1 - 3 * η) * r ≤ ε * m t - k t := ht
  have ht' : m t' ≤ (1 + 4 * η) * r := ht'
  have hst := step t htT t' htMem5
  have hm : (1 - 3 * η) * r ≤ m t := by
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hε, hk t]
  have h7 : m t - (1 - 3 * η) * r ≤ 7 * η * r + k t := by linarith
  have hKLe : k t ≤ η * r := by
    nlinarith [mul_le_mul_of_nonneg_left h7 hε.le, mul_le_mul_of_nonneg_right hε' (hk t),
      mul_le_mul_of_nonneg_right hε' hEtaRNonneg]
  exact ⟨t, htT, abs_le.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging
