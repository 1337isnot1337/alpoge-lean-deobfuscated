/- Reading edition
Collects elementary positivity and monotonicity facts on weighted radicals and tame
conductors to convert families of constant bounds into uniform statements indexed by ε.
-/

module

public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

private lemma one_le_weightedRadical (x k : ℤ) : 1 ≤ weightedRadical x k := by
  unfold weightedRadical
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma curveWeightedRadical_rpow_mono (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (curveWeightedRadical W : ℝ) ^ a ≤ (curveWeightedRadical W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_weightedRadical W.c₄ W.Δ) hab

private lemma logTameCond_nonneg {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ logTameCond2 W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma exists_inv_succ_le {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem uniform_constant_corollaries : ExplicitBoundsImplyQualitativeBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_inv_succ_le hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (curveWeightedRadical_rpow_mono W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_inv_succ_le hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (curveWeightedRadical_rpow_mono W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_inv_succ_le hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_inv_succ_le hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logTameCond_nonneg W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_inv_succ_le hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logTameCond_nonneg W)) le_rfl

end ArithmeticResults
