/- Reading edition
Bounds squared norms of gathered elements and projected shifts using the automorphism
count and log T, and gives a separate coordinate partition bound.
-/

module

public import P.Zeta.J.JointCoordinateNormAndSizeBounds
public import P.Zeta.P.PartitionAndGatheredProfileNormBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RefinedSetup

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

theorem one_le_rescaled_T : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.hTPrimeEq]
  exact one_le_pow₀ (le_trans (by norm_num) R.hundred_le)

theorem gather_at_norm_sq_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (ha : ShiftChainCondition Support2.w R.sc' R.depth6 R.B' m a)
    (hq : IsAdmissibleExtension Support2.w R.sc' m q) {X : SampleDomain → ResidueVector Support2.w.D q} (hX : Uniform2 X) :
    norm2 (R.ℛ.evalOrZero a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.hFourLeExponent
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le R.ℛ (by omega) (by omega) ha ha hq hX
  rw [inner_self] at h1
  have hAbsUpper := (abs_le.mp h1).2
  obtain ⟨_, _, g, hApply, _, hon⟩ := ha
  have hOneLeT := R.one_le_rescaled_T
  have hTPos : (0 : ℝ) < R.sc'.T := by linarith
  have hKEtaLeLogT : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le hTPos).2 hApply.1.2.2.1
  have hDiagonalBound : totalCrossEnergy m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold totalCrossEnergy
    calc ∑ τ, crossEnergy m (a τ) (a τ) ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (selfPairing_le (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left hKEtaLeLogT (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hETSqLeOne : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have hTSqLeTPow : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.depth6 := pow_le_pow_right₀ hOneLeT (by omega)
    have hTPowPos : (0 : ℝ) < R.sc'.T ^ R.depth6 := by positivity
    rw [inv_mul_le_iff₀ hTPowPos, mul_one]
    exact hTSqLeTPow
  linarith

theorem projected_shift_norm_sq_le {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) (hT : ∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)))
    (hA : IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q) :
    norm2 (R.gatheredBoxSum X) ^ 2 ≤
      Fintype.card R.ComponentIndex2 * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.exponentBound * Real.log R.sc'.T + 1) := by
  have := Support2.qNeZero
  have h1 : Uniform2 (pair2 (fun o k => X k o) (fun o b => blockPoints b o)) := h
  have hXNondegenerate : Uniform2 (fun o k => X k o) := Locality.nondegenerate_fst_of_pair h1
  have hs := ZetaTheory.WeightedNormEstimates2.norm_finset_box_sum_sq_eq_sum_sq Support2.w hXNondegenerate (fun k => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k))
    (fun k => R.ℛ.outputNode (X k) (hT k) hA (R.primary_coordinate_nondegenerate h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.primary_coordinate_nondegenerate h k))
  rw [show R.gatheredBoxSum X = coneSum Finset.univ (fun k => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k)) from rfl, hs]
  calc ∑ k, norm2 (R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k)) ^ 2
      ≤ ∑ _k : R.ComponentIndex2, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Support2.exponentBound * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.gather_at_norm_sq_le (hT k) hA (R.primary_coordinate_nondegenerate h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem coordinate_partition_norm_sq_le {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) :
    norm2 (R.coordinatePartition X blockPoints) ^ 2 ≤ Fintype.card R.ComponentIndex2 * Fintype.card Support2.w.D * Real.log Support2.q := by
  have := Support2.qNeZero
  have hL := R.derived_coordinates_loc h
  rw [show R.coordinatePartition X blockPoints = partitionValue Support2.w.W _ from rfl, normFromZero_partitionElement_sq hL]
  refine le_trans (ZeroEstimates.entropy_le_log_card hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end ZetaTheory.RefinedSetup
