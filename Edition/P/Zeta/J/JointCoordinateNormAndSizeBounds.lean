/- Reading edition
Bounds a squared norm using the combined coordinate count and log q, and bounds the total
number of indices by summing fiber sizes.
-/

module

public import P.Zeta.J.JointCoordinateLocalityAndMoments
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RefinedSetup

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

theorem joint_partition_norm_sq_le {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) (hQq : ((Q : ℝ) ^ R.r') ≤ Support2.q) :
    norm2 (R.jointCoordinatePartition X blockPoints) ^ 2 ≤ ((Support2.I : ℝ) + Fintype.card R.ComponentIndex2) * Fintype.card Support2.w.D * Real.log Support2.q := by
  have := Support2.qNeZero
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.hQPrime.ne_zero⟩
  have hL := R.reduced_lifts_and_coordinates_loc h
  rw [show R.jointCoordinatePartition X blockPoints = partitionValue Support2.w.W _ from rfl, normFromZero_partitionElement_sq hL]
  refine le_trans (ZeroEstimates.entropy_le_log_card hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have hOneLeQ : (1 : ℝ) ≤ Support2.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hQPowPos : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.hQPrime.pos) _
  have hlq : 0 ≤ Real.log Support2.q := Real.log_nonneg hOneLeQ
  have hLogQPowLeLogQ : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log Support2.q := Real.log_le_log hQPowPos hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at hLogQPowLeLogQ ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Support2.w.D), Nat.cast_nonneg (α := ℝ) Support2.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.ComponentIndex2),
    mul_le_mul_of_nonneg_left hLogQPowLeLogQ (mul_nonneg (Nat.cast_nonneg (α := ℝ) Support2.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card Support2.w.D)))]

theorem component_interval_le {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ Support2.x) (hq : (R.q₀ : ℝ) ≤ 2 * Support2.x ^ k) :
    (R.componentInterval : ℝ) ≤ 2 * k * Support2.x + 4 := by
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) Support2.hEtaLower4
  have hPos : 0 < R.agreeOn := div_pos hη (by exact_mod_cast R.hMZeroPos)
  have hf1 : R.agreeOn ≤ 1 / 50 := by
    have hXNegSixLeOne : Support2.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.hEtaDivUpper
    have : Support2.η * Support2.x ^ (-6 : ℝ) ≤ Support2.η := mul_le_of_le_one_right hη.le hXNegSixLeOne
    show Support2.η / R.M₀ ≤ 1 / 50
    linarith [Support2.etaLe]
  have hW : 1 / 2 ≤ R.agreeOn * blockLength R.agreeOn := by
    have h1 : Real.log 2 / R.agreeOn - 1 < blockLength R.agreeOn := Nat.sub_one_lt_floor _
    have h2 : R.agreeOn * (Real.log 2 / R.agreeOn - 1) = Real.log 2 - R.agreeOn := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have hOneLeQ2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hLogNonneg : 0 ≤ R.logBaseModulus := Real.log_nonneg hOneLeQ2
  have hLogLeOneAddKx : R.logBaseModulus ≤ 1 + k * Support2.x := by
    have hxk : 0 < Support2.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.logBaseModulus ≤ Real.log (2 * Support2.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log Support2.x ≤ Support2.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn) ≤ 2 * R.logBaseModulus := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn) from div_nonneg hLogNonneg (by linarith))
  show ((⌈R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem index_count_le_block_count_mul_size : (Support2.N : ℝ) ≤ Support2.I * Support2.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin Support2.N)))
    (t := (Finset.univ : Finset (Fin Support2.I))) (f := Support2.matrixBlock) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin Support2.I, ((Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card : ℝ)) ≤ ∑ _b : Fin Support2.I, Support2.x :=
        Finset.sum_le_sum fun b _ => Support2.card_fiber_le b
    _ = Support2.I * Support2.x := by simp

end ZetaTheory.RefinedSetup
