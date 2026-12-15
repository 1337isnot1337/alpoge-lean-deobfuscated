/- Reading edition
Shows that summing a doubly periodic function over a rectangle of complete periods
multiplies its fundamental square sum by the number of periods.
-/

module
public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

private theorem sum_periodic_blocks (m k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j i, g (m * j + i) = g i) :
    ∑ i ∈ Finset.range (m * k), g i = k * ∑ i ∈ Finset.range m, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hg k]
    push_cast
    ring

private theorem mul_add_modEq_remainder (m j i : ℕ) : ((m * j + i : ℕ) : ℤ) ≡ i [ZMOD m] :=
  Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by push_cast; ring⟩

theorem sum_periodic_rectangle : PeriodicRectangleSum := by
  intro m k l φ hφ
  have inner (a : ℤ) : ∑ b ∈ Finset.range (m * l), φ a b = l * ∑ b ∈ Finset.range m, φ a b :=
    sum_periodic_blocks m l (fun b => φ a b)
      fun j i => hφ _ _ _ _ rfl (mul_add_modEq_remainder m j i)
  simp only [inner, ← Finset.mul_sum]
  rw [sum_periodic_blocks m k (fun a => ∑ b ∈ Finset.range m, φ a b)
    fun j i => Finset.sum_congr rfl fun b _ => hφ _ _ _ _ (mul_add_modEq_remainder m j i) rfl]
  ring

end ArithmeticResults.ConductorCount2
