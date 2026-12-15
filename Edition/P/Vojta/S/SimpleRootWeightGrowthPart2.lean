/- Reading edition
Bounds a recursively defined simple root weight by a power expression, compares it with
the base growth function and the next growth function, and assembles the resulting
quantitative statement.
-/

module

public import P.Vojta.W.WittIdentityAndHeightTransferHypothesesPart2
public import P.Arithmetic.E.ExplicitWittFrameTransferCostPart2

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation

private theorem simple_root_weight_bound_le_two_mul_pow (N c n : ℕ) : coefficientBound4 N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [coefficientBound4, pow_zero]; omega
  | succ n ih =>
    rw [coefficientBound4, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem two_mul_pow_le_base_growth {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ baseGrowth a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = baseGrowth a (N + c) := rfl

private theorem base_growth_le {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    baseGrowth a b ≤ G' b := by
  obtain ⟨⟨hmono, hGrowth⟩, hGAux⟩ := h
  have hIdLeG : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hGrowth x)
  have hBLeIterate : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hIdLeG 8 b
  calc baseGrowth a b ≤ G b := hGrowth b
    _ ≤ G (G^[8] b) := hmono hBLeIterate
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hGAux b

theorem simple_root_weight_step : WeightedRootBoundOfForwardStep := by
  intro a G G' h N c n hn
  exact ⟨coefficientBound4 N c n, (simple_root_weight_bound_le_two_mul_pow N c n).trans ((two_mul_pow_le_base_growth hn).trans
    (base_growth_le h _)), ArithmeticCore.UniformSelection.Loc.Sized2.simple_root_weight_bound_of_input weighted_span_laws N c n⟩

end ArithmeticCore.V.FourPointHypotheses

end
