/- Reading edition
P.M97415 · Why does a bound for xⁿ leave only finitely many (x, y, n, q)?

Consider 1 + x + ⋯ + xⁿ⁻¹ = y^q with x, y, q ≥ 2 and n ≥ 3. The hypothesis is the bound
xⁿ ≤ (4K)¹⁷ of P.M94984 for some K and for all these solutions.

Each of the four unknowns is at most xⁿ (source lines 10–16). For x this is clear. Since x ≥ 2,
the sum is smaller than the next power, so y ≤ y^q < xⁿ. The exponents are bounded by powers of
2: n < 2ⁿ ≤ xⁿ, and q < 2^q ≤ y^q < xⁿ because y ≥ 2.

So x, y, n and q all lie between 0 and (4K)¹⁷ rounded down, and there are finitely many
quadruples (lines 20–25).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem geometric_sum_params_le_pow {x y n q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : n ≠ 0)
    (hq : q ≠ 0) (h : ∑ i ∈ Finset.range n, x ^ i = y ^ q) :
    x ≤ x ^ n ∧ y ≤ x ^ n ∧ n ≤ x ^ n ∧ q ≤ x ^ n := by
  have hyx : y ^ q < x ^ n := h ▸ Nat.geomSum_lt hx fun k hk => Finset.mem_range.mp hk
  refine ⟨Nat.le_self_pow hn x, (Nat.le_self_pow hq y).trans hyx.le,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx n), ?_⟩
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy q)).trans hyx.le

theorem finite_geometric_power_solutions : GeometricSumPowerFiniteOfBound := by
  rintro ⟨K, hK⟩
  have hfin := Set.finite_Iic ⌊(4 * K) ^ 17⌋₊
  refine (hfin.prod <| hfin.prod <| hfin.prod hfin).subset ?_
  rintro ⟨x, y, n, q⟩ ⟨hx, hy, hn, hq, h⟩
  have hN : x ^ n ≤ ⌊(4 * K) ^ 17⌋₊ := Nat.le_floor (by exact_mod_cast hK x y n q hx hy hn hq h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := geometric_sum_params_le_pow hx hy (by omega) (by omega) h
  exact ⟨h₁.trans hN, h₂.trans hN, h₃.trans hN, h₄.trans hN⟩

end ArithmeticResults
