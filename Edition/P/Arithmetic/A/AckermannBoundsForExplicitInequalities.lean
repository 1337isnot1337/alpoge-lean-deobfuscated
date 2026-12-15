/- Reading edition
Bounds arithmetic operations and recursive parameters by iterated Ackermann functions,
then absorbs the explicit constant and radical power into a single exponent of ack 13 28.
-/

import P.Arithmetic.O.OddRadicalFrameAndPowerBoundReductions
import P.Consequences.E.ExplicitNumberFieldPolynomialTransfer
import P.Consequences.C.ComputableBinaryRadicalConstants

namespace ArithmeticCore.DiophantineExamples.ExplicitInequalities2
open ArithmeticResults

theorem ack_add_right_le_add_left (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem iterate_ack_le_ack_succ2 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem add_mul_pow_le_of_ack_four {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (iterate_ack_le_ack_succ2 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem add_mul_pow_le_ack_add_seven {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  add_mul_pow_le_of_ack_four ha hb ((ack_add_right_le_add_left 4 x 3).trans (ack_mono_left x (by omega)))

theorem self_pow_le_iterate_ack_four (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (add_mul_pow_le_of_ack_four le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.of_le_ack_iterate {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .of_le_ack_iterate (add_mul_pow_le_ack_add_seven m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .of_le_ack_iterate (add_mul_pow_le_ack_add_seven m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .of_le_ack_iterate (add_mul_pow_le_ack_add_seven m ha.le hb.le).2.2
theorem Le.of_le_ack {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .of_le_ack_iterate (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .of_le_ack_iterate (k.le.trans (lt_ack_right _ _).le)
theorem Le.base_proof (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "bound_by_arithmetic_rules" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.base_proof (by omega))

theorem le_bounds_of_descent {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (descentDegreeBound e) ∧ Le 0 (j + 30) x (descentHeightBound e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (splitAbcPrecisionIndex e H n) ∧ Le 0 (j + 30) x (splitGapErrorBound e H n) ∧
    Le 0 (j + 30) x (gapTransferErrorBound e H) ∧ Le 0 (j + 30) x (degreeHeightBound e H) := by
  have a : Le 0 (j + 4) x (polynomialFactorSizeBound e H) := by unfold polynomialFactorSizeBound; bound_by_arithmetic_rules
  have b : Le 0 (j + 18) x (descentFactorHeightBound e H) := by
    unfold descentFactorHeightBound; rw [polynomialFactorSizeBound.eq_1 (2 * e + 1)]; unfold descentAuxiliaryHeightBound scaledEvaluationHeightBound criticalValueHeightBound; bound_by_arithmetic_rules
  have c : Le 0 (j + 5) x (linearFactorExponentBound e H) := by unfold linearFactorExponentBound; bound_by_arithmetic_rules
  have d : Le 0 (j + 12) x (splitAuxCoefficientBound e H) := by unfold splitAuxCoefficientBound; bound_by_arithmetic_rules
  unfold descentDegreeBound descentHeightBound compositionFactorBound splitAbcPrecisionIndex splitGapErrorBound gapTransferErrorBound degreeHeightBound
    rationalHeightErrorBound polynomialCountBound polynomialQuotientSizeBound splitAuxDegreeBound
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> bound_by_arithmetic_rules

theorem graded_map_le_of_low_weight (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (descentAbcPrecisionIndex k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (descentGapErrorBound k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (le_bounds_of_descent hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, hThreeIterates⟩, hCurveVanish, hAckFiveScale, -⟩ := le_bounds_of_descent hx he hH hn
    have hLeZero : Le 0 (j + 30) x (descentHeightBound e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 hLeZero hThreeIterates
    refine ⟨(hCurveVanish.mono (by omega)).max (t1.mono (by omega)), (hAckFiveScale.mono (by omega)).max ?_⟩
    exact ((t2.add ((le_bounds_of_descent hx s1 hLeZero hThreeIterates).2.2.2.1.mono (by omega))).add
      ((le_bounds_of_descent hx s1 s2 hThreeIterates).2.2.2.2.mono (by omega))).mono (by omega)

theorem le_final_bounds {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K)) ∧
      Le 5 19 x (2 * quadraticDegreeBound ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by bound_by_arithmetic_rules
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (quadraticDegreeBound n) := by unfold quadraticDegreeBound; bound_by_arithmetic_rules
  have h2 : Le 5 4 x (auxDegreeBound3 n) := by unfold auxDegreeBound3; bound_by_arithmetic_rules
  have h3 : Le 5 6 x (G (auxDegreeBound3 n ^ 4)) := .of_le_ack (hG _) le_rfl (by bound_by_arithmetic_rules)
  have h4 : Le 5 7 x (coeffHeightBound2 n + 1) := by unfold coeffHeightBound2; bound_by_arithmetic_rules
  have h5 : Le 5 7 x (2 * quadraticDegreeBound n) := by bound_by_arithmetic_rules
  have hLeSquare : Le 5 4 x (6 * n ^ 2) := by bound_by_arithmetic_rules
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K d (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans hLeSquare.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := graded_map_le_of_low_weight (Le.base_proof (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (polynomialTransferDenominator d (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) := .of_le_ack (a.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
    have b : Le 5 9 x (polynomialTransferConstant d (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) := .of_le_ack (b.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
    have c : Le 5 13 x (K (polynomialTransferDenominator d (coeffHeightBound2 n) (2 * quadraticDegreeBound n))) := .of_le_ack (hK _) (by omega) (by bound_by_arithmetic_rules)
    refine Le.le ?_
    unfold binaryRadicalConstant; bound_by_arithmetic_rules⟩
  unfold bound scaledGrowthBound
  constructor <;> bound_by_arithmetic_rules

theorem bound_mul_pow_le_ack_thirteen_pow {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * quadraticDegreeBound ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (add_mul_pow_le_ack_add_seven (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := le_final_bounds hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (iterate_ack_le_ack_succ2 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end ArithmeticCore.DiophantineExamples.ExplicitInequalities2
