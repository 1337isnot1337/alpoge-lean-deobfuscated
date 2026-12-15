/- Reading edition
Proves closure laws for bounds |x| ≤ Qʷ under monotonicity, products, sums, powers, square
roots, natural casts and finite sums with bounded cardinality.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData

namespace ArithBounds

def HeightMono : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → AbsPowBound Q x w → w ≤ w' →
  AbsPowBound Q x w'

def HeightMul : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [AbsPowBound Q x w]
  [AbsPowBound Q y w'], AbsPowBound Q (x * y) (w + w')

def HeightAdd : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [AbsPowBound Q x w]
  [AbsPowBound Q y w'], AbsPowBound Q (x + y) (max w w' + 1)

def HeightPow : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [AbsPowBound Q x w],
  AbsPowBound Q (x ^ k) (k * w)

def HeightSqrt : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [AbsPowBound Q x w],
  AbsPowBound Q (√x) ((w + 1) / 2)

def HeightNatCast : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], AbsPowBound Q (k : ℝ) k

def HeightFinsetSum : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, AbsPowBound Q (f i) w) → AbsPowBound Q (∑ i ∈ s, f i) (k + w)

theorem height_mono2 : HeightMono := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem height_mul : HeightMul := by
  intro Q x y w w' hQ hx hy
  have hQNonneg : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hQNonneg.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg hQNonneg.le _)

theorem height_add : HeightAdd := by
  intro Q x y w w' hQ hx hy
  have hQBound : (2 : ℝ) ≤ Q := hQ.out
  have hQLower : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ hQLower (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ hQLower (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem height_pow : HeightPow := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem height_sqrt : HeightSqrt := by
  intro Q x w hQ hx
  have hQLower : (1 : ℝ) ≤ Q := hQ.out
  have hQNonneg : 0 < Q := zero_lt_one.trans_le hQLower
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ hQNonneg.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ hQLower (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg hQNonneg.le m))

theorem height_natCast : HeightNatCast := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem height_finset_sum : HeightFinsetSum := by
  intro ι Q s f w k hQ hcard hf
  have hQNonneg : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hQNonneg.ne', zpow_natCast]

end ArithBounds
