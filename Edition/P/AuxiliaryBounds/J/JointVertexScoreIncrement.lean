/- Reading edition
Gives a constant c such that the Frobenius score of the joint vertex submodule at level
n+1 dominates the level n score plus step scores, minus quadratic logarithmic and
dimension-drop error terms.
-/

module
public import P.AuxiliaryBounds.E.ExpansionMatrixGenericFiber
public import P.AuxiliaryBounds.F.FrobeniusScoreUnderIntegerMatrixMap
public import P.AuxiliaryBounds.G.GeneratedSubobjectClosure
public import P.AuxiliaryBounds.F.FrobeniusScoreMatrixInvariance
public import P.AuxiliaryBounds.S.SymmetricPowerExpansionContainments
public import P.AuxiliaryBounds.S.ShiftedSubmoduleDimensionBound
public import P.AuxiliaryBounds.I.IntegralSlotMatrixBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem frobenius_score_step_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.ExpansionData k), E.IsAdapted (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.StepSandwich E s W → ∀ n : ℤ,
      h.normalizedDegreeScore (jointVertexSub E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedDegreeScore ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.normalizedDegreeScore (jointVertexSub E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, hCPos, hSmallDist⟩ := IntegralControl.exists_integer_control_matrix (h := h)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set logCard : ℝ := Real.log (Fintype.card h.D) with hDLeMul
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) hLogTwo.le
  have hD0 : 0 ≤ logCard := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * logCard, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨points, hinj, hN, hBound⟩ := hSmallDist hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have hOneLeSum : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have hOneLeH : 1 ≤ E.H := E.one_le
  set Z := LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with hDataZ
  have hGenZ : h.W.Generated Z := IntegralControl.generated_sigmaTensor fun p => (E.fin p.1).2 _
  have hAux := jointVertexSub_generated E s n (2 * ∑ v, s v + 1)
  have hGenSum : h.W.Generated ((jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum Z) := IntegralControl.generated_blockSum hAux hGenZ
  have hGenPow : h.W.Generated (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    IntegralControl.generated_pow (hW.word _)
  have hle := IntegralControl.pow_le_joint_block_sum E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.score_diff_le_map_of_bounded_matrix hGenSum hGenPow hle points hinj hN1 hN
  rw [hBound, IntegralControl.frobenius_score_map_injective (by rw [hcard, Fintype.card_fin]) points hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have hEvalEq : h.normalizedDegreeScore ((jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum Z) =
      h.normalizedDegreeScore (jointVertexSub E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedDegreeScore ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.score_blockSum _ _ hAux hGenZ, hDataZ, h.toExt.score_sigmaTensor_eq_sum (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.normalizedDegreeScore ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.normalizedDegreeScore (jointVertexSub E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.normalizedDegreeScore (jointVertexSub E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [hEvalEq, hT] at hrel
  have hDegAux := IntegralControl.dim_shifted_le_mul_dim hk E hW n
  have hDimSubPow : FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteRankModel.size2 (W (n + 2)) := by
    rw [FiniteRankModel.dim_pow, hcard]
  have hΔ : 0 ≤ FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2)) :=
    sub_nonneg.2 (FiniteRankModel.dim_mono (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have hCastSum : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at hDegAux
  rw [hCastSum] at hDimSubPow hrel
  have hOneLeHReal : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast hOneLeH
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast hOneLeSum
  have hCastEq : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have hLogEq : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [hCastEq, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have hLogNonneg : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * sizeLogCost (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : sizeLogCost (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ sizeLogCost (12 * ∑ v, s v) :=
      sizeLogCost_mono (by omega)
    have h2 : sizeLogCost (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold sizeLogCost
      push_cast
      ring_nf
    linarith
  have hOneLeLog : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with hSigmaDef
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with hEllDef
  set Δ : ℝ := FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2)) with hDeltaDef2
  set ell : ℝ := Real.log (24 * σ) with hLogSigmaDef
  set logHeight : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with hLambdaDef2
  have hLogTwoLe : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have hEllNonneg : 0 ≤ ℓ := hLogTwo.le.trans hLogTwoLe
  have hLogHeightLe : logHeight ≤ (a + 3) * σ * ℓ := by
    rw [hLogEq]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ hLogTwo.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left hLogTwoLe ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 hEllNonneg)
    nlinarith
  have hDiff : (FiniteRankModel.size2 ((jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum Z) -
      FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * logHeight ≤
      (4 * (a + 3) + 36 + 36 * logCard) * σ ^ 2 * ℓ * Δ := by
    have hX : FiniteRankModel.size2 ((jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum Z) -
        FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [hDimSubPow, hDeltaDef2]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) hEllNonneg
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) hEllNonneg) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX hLogNonneg
    have h2 : (3 * σ + 1) * Δ * logHeight ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left hLogHeightLe (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * logCard) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * logCard ≤ 36 * logCard * σ * ell := by
    have h1 : 0 ≤ logCard * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ logCard * σ * (ell - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * ell := by
    have : 0 ≤ ell := by linarith
    positivity
  linarith only [hrel, hDiff, hM1, hM2, hA]

end ExpansionMatrix
end ZeroEstimates.Field
