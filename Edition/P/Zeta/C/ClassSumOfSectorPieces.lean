/- Reading edition
Shows that, when 1 ≤ Support2.x, summing R.S k τ u over the pieces k with
R.pieceBlock k = b reproduces R.extendedProfile2 b τ u for each Galois automorphism τ
and real parameter u.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowExponent bound5 upperExponent : ℕ}

theorem bucket_S_sum_eq_add_complement (R : RefinedSetup Support2 K₀ Q cH windowExponent bound5 upperExponent) (hx : 1 ≤ Support2.x) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, R.S k.1 τ u = R.extendedProfile2 b τ u := by
  classical
  have hx0 : 0 < Support2.x := by linarith
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hXNegSixLeOne : Support2.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hAgreeOnPos : 0 < R.agreeOn := by
    unfold RefinedSetup.agreeOn
    exact div_pos hη (by exact_mod_cast R.hMZeroPos)
  have hf1 : R.agreeOn ≤ 1 / 10 := by
    unfold RefinedSetup.agreeOn
    have := R.hEtaDivUpper
    have h1 : Support2.η * Support2.x ^ (-6 : ℝ) ≤ Support2.η := mul_le_of_le_one_right hη.le hXNegSixLeOne
    linarith [Support2.etaLe]
  have hL : 0 ≤ R.logBaseModulus := by
    unfold RefinedSetup.logBaseModulus
    exact Real.log_nonneg (by exact_mod_cast R.hqZeroPrime.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.pieceBlock k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [RefinedSetup.extendedProfile2, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ZeroDensityData.stepFiber bucketWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : Support2.matrixBlock ν = b <;> simp [h, RefinedSetup.pieceBlock, RefinedSetup.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [RefinedSetup.pieceBlock, hb'])
      (by simp)]
    simp only [RefinedSetup.pieceBlock, RefinedSetup.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) i τ u) R.componentInterval]
    exact sum_blocks_eq hAgreeOnPos hf1 hL τ u

end ZetaTheory.CorrelationBound
