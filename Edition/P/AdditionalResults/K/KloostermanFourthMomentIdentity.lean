/- Reading edition
Expands the fourth moment over both coefficients as n² times the number of unit quadruples
with equal pair sums and inverse pair sums.
-/

module

public import P.AdditionalResults.K.KloostermanSumSymmetries
public import P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples

@[expose] public section

namespace ZMod

private lemma conj_kloostermanSum (n : ℕ) [NeZero n] (a b : ZMod n) :
    (starRingEnd ℂ) (kloostermanSum n a b) =
      ∑ x : (ZMod n)ˣ, stdAddChar (-(a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) := by
  rw [kloostermanSum, map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]

private lemma kloosterman_norm_pow_four_expand (n : ℕ) [NeZero n] (a b : ZMod n) :
    ((‖kloostermanSum n a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ,
        stdAddChar (a * (((x.1 : ZMod n) + (x.2.1 : ZMod n)) -
          ((x.2.2.1 : ZMod n) + (x.2.2.2 : ZMod n)))) *
        stdAddChar (b * ((((x.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.1⁻¹ : (ZMod n)ˣ) : ZMod n)) -
          (((x.2.2.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.2.2⁻¹ : (ZMod n)ˣ) : ZMod n)))) := by
  have h4 : ((‖kloostermanSum n a b‖ ^ 4 : ℝ) : ℂ) =
      (kloostermanSum n a b * kloostermanSum n a b) *
        ((starRingEnd ℂ) (kloostermanSum n a b) * (starRingEnd ℂ) (kloostermanSum n a b)) := by
    have h := Complex.mul_conj' (kloostermanSum n a b)
    push_cast
    linear_combination (-(kloostermanSum n a b * (starRingEnd ℂ) (kloostermanSum n a b)) -
      (‖kloostermanSum n a b‖ : ℂ) ^ 2) * h
  rw [h4, conj_kloostermanSum, kloostermanSum]
  simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
    Finset.sum_congr rfl fun x₄ _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring


theorem kloosterman_fourth_moment (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ∑ b : ZMod n, ‖kloostermanSum n a b‖ ^ 4 =
      (n : ℝ) ^ 2 * (equalSumInvSumQuadruples (ZMod n)).card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, kloosterman_norm_pow_four_expand]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar n), ZMod.card]
  rw [equalSumInvSumQuadruples, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_eq_zero]
  split_ifs <;> simp_all [sq]

end ZMod
