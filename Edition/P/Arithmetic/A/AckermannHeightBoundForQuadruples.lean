/- Reading edition
Converts uniform counting estimates into an explicit Ackermann bound for the logarithmic
height of nondegenerate zero-sum quadruples outside the exceptional eighth-power locus.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction
import P.Arithmetic.A.AckermannBoundsForExplicitInequalities
import P.Consequences.C.ComposedComputableHeightConstants

namespace ArithmeticCore.DiophantineExamples.Field
open ArithmeticResults ArithmeticCore.DiophantineExamples.ExplicitInequalities2 NumberField Height Module

def AckermannQuadrupleHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), NondegenerateZeroSum s →
  (GaussNorm.OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * smallOrderCount s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem le_final_bounds {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (composedConstUniform polynomialTransferDenominator polynomialTransferConstant A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by bound_by_arithmetic_rules
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (quadraticDegreeBound n) := by unfold quadraticDegreeBound; bound_by_arithmetic_rules
  have h2 : Le 5 4 x (auxDegreeBound3 n) := by unfold auxDegreeBound3; bound_by_arithmetic_rules
  have h3 : Le 5 6 x (G (auxDegreeBound3 n ^ 4)) := .of_le_ack (hG _) le_rfl (by bound_by_arithmetic_rules)
  have h4 : Le 5 7 x (coeffHeightBound2 n + 1) := by unfold coeffHeightBound2; bound_by_arithmetic_rules
  have h5 : Le 5 7 x (2 * quadraticDegreeBound n) := by bound_by_arithmetic_rules
  have h6 : Le 5 4 x (6 * n ^ 2) := by bound_by_arithmetic_rules
  have h7 : Le 5 7 x (scaledGrowthBound G n) := by unfold scaledGrowthBound; bound_by_arithmetic_rules
  have hAuxBound : Le 5 8 x (d * scaledGrowthBound G n) := by bound_by_arithmetic_rules
  have hGrowth : Le 5 9 x (G (d * scaledGrowthBound G n)) := .of_le_ack (hG _) le_rfl hAuxBound
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * scaledGrowthBound G n + 1)).sup fun p =>
      composedConstUniform polynomialTransferDenominator polynomialTransferConstant A p.1 (coeffHeightBound2 n) p.2 (2 * quadraticDegreeBound n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans h6.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans hAuxBound.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := graded_map_le_of_low_weight (Le.base_proof (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (polynomialTransferDenominator e (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) := .of_le_ack (a.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
    have b : Le 5 9 x (polynomialTransferConstant e (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) := .of_le_ack (b.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
    have c : Le 5 13 x (A m (polynomialTransferDenominator e (coeffHeightBound2 n) (2 * quadraticDegreeBound n))) := .of_le_ack (hA _ _) (by omega) (by bound_by_arithmetic_rules)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  bound_by_arithmetic_rules

theorem ackermann_height_of_uniform_count {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : HeightBoundStatement2 e C G (fun m => G m * (2 * m + 3)) (composedConstUniform polynomialTransferDenominator polynomialTransferConstant A)) : AckermannQuadrupleHeightBound := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (add_mul_pow_le_ack_add_seven (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (iterate_ack_le_ack_succ2 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (ExplicitInequalities2.le_final_bounds hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (le_final_bounds hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end ArithmeticCore.DiophantineExamples.Field
