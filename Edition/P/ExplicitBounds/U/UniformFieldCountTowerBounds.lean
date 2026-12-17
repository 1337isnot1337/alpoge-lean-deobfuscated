/- Reading edition
Bounds two transformed constants by a common six-level exponential tower.
Given those two domination bounds and a core discriminant support count bound,
it derives the five-component uniform field and torsion bounds. Warning:
`shiftedCubicConstant F g` is F evaluated at (g + 1) ^ 3, and
`scaledQuadraticConstant F g` is (g + 1) ^ (g + 3) * F (g ^ 2). The
ramification and torsion readings live in the theorem names, not in the
displayed inequalities. `tower_mono5` is a shared name left unchanged. It is
monotonicity in the top argument at fixed level.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.AllTowerCountsReduction
open CountingFields2 _root_.StatementData

theorem tower_add_one_le_tower_succ (h x : ℕ) : expTower h x + 1 ≤ expTower h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ expTower h x + 1 ≤ 2 ^ expTower h (x + 1)
    have h₁ : 1 ≤ 2 ^ expTower h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (expTower h x + 1) ≤ 2 ^ expTower h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem tower_mono5 {h x y : ℕ} (hxy : x ≤ y) : expTower h x ≤ expTower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem le_tower (h x : ℕ) : x ≤ expTower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem tower_sq_le_tower_succ (h x : ℕ) : expTower (h + 2) x ^ 2 ≤ expTower (h + 2) (x + 1) := by
  show (2 ^ expTower (h + 1) x) ^ 2 ≤ 2 ^ expTower (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ expTower h x * 2 ≤ 2 ^ expTower h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (tower_add_one_le_tower_succ h x)

theorem ramification_count_factor_le_tower (g : ℕ) : shiftedCubicConstant (fun g => expTower 6 (7 * (g + 4) ^ 4)) g ≤
    expTower 6 ((g + 2) ^ 27) := by
  show expTower 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ expTower 6 ((g + 2) ^ 27)
  refine tower_mono5 ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem torsion_bound_le_tower (g : ℕ) :
    scaledQuadraticConstant (shiftedCubicConstant fun g => expTower 6 (7 * (g + 4) ^ 4)) g ≤ expTower 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * expTower 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ expTower 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ expTower 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ expTower 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (le_tower 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * expTower 6 x ≤ expTower 6 x * expTower 6 x := Nat.mul_le_mul_right _ hp
    _ = expTower (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ expTower (4 + 2) (x + 1) := tower_sq_le_tower_succ 4 x
    _ ≤ expTower 6 ((g + 2) ^ 27) := tower_mono5 hx

theorem all_counts_of_core_and_bounds {G G' : ℕ → ℕ} (hf : ∀ g, shiftedCubicConstant G g ≤ G' g)
    (ht : ∀ g, scaledQuadraticConstant (shiftedCubicConstant G) g ≤ G' g) (core : DiscriminantSupportCountBound G) :
        CountingFieldsBounds2.UniformFieldAndTorsionBounds G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := CountingFieldsBounds2.UniformCountConsequences.counting_bounds_of_core core
  exact ⟨fun g d hd m hm => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h₁ g d hd m hm) subset_rfl
    (CountingFieldsBounds2.scaled_rpow_le (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h₂ g d hd D hD) subset_rfl (CountingFieldsBounds2.scaled_rpow_le (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h₃ g d hd X hX) subset_rfl
        (CountingFieldsBounds2.scaled_rpow_le (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h₄ g d a hd ha X hX) subset_rfl
            (CountingFieldsBounds2.scaled_rpow_le (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (CountingFieldsBounds2.scaled_rpow_le (ht g) (abs_nonneg _) _)⟩

end ArithBounds.CountingFieldsBounds2.TowerConstants2.AllTowerCountsReduction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2

theorem all_counts_of_core_tower_bound : AllTowerCountsReduction :=
  AllTowerCountsReduction.all_counts_of_core_and_bounds AllTowerCountsReduction.ramification_count_factor_le_tower
      AllTowerCountsReduction.torsion_bound_le_tower

end ArithBounds.CountingFieldsBounds2.TowerConstants2
