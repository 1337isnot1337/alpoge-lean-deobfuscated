/- Reading edition
Combines two expansion matrix estimates to establish the required predicate for every real
parameter above a fixed threshold.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.J.JointVertexScoreReduction
public import P.AuxiliaryBounds.J.JointVertexScoreIncrement
public import P.ZeroEstimates.I.IntegerStepSupportAndTelescopingBounds
public import P.ZeroEstimates.I.IntegerIntervalSumReindexing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace AdaptedSectionFiniteness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_towerSpanBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.towerSpanBound supportedSet := by
  classical
  obtain ⟨cF, hcF, hG⟩ := ExpansionMatrix.exists_degree_le_prefix_cells_add_tail (h := h)
  obtain ⟨cR, hcR, hR⟩ := ExpansionMatrix.frobenius_score_step_lower_bound (h := h)
  refine ⟨5 * cR + 8 * cF + 1, fun supportedSet hcLarge => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have hOneLeSg : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, LocalModels.IsIntegerStep (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.eval2 (0, 1) with hF
  have hFProperty : h.isFiniteBasic F := ExpansionMatrix.genericFiber_isFiniteBasic E h₀
  have hIntegerStepMulSg : LocalModels.IsIntegerStep F (m * sg) := ExpansionMatrix.genericFiber_isIntegerStep E h₀ hm
  set g : ℤ → ℝ := fun j => h.normalizedDegreeScore (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.normalizedDegreeScore (ExpansionMatrix.jointVertexSub E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.normalizedDegreeScore (ExpansionMatrix.jointVertexSub E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedDegreeScore ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with hDataZ
  set w : ℤ → ℝ := fun j => FiniteRankModel.size2 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set logSigma := Real.log (24 * (sg : ℝ)) with hLogSigma2
  have hASubErrorLeSumAddB : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := ExpansionMatrix.joint_vertex_score_le_steps_add_tail hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - cR * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - cR * sg * logSigma ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.negativeDegreeIntegral F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    ExpansionMatrix.height_eq_neg_sum_scores hFProperty hIntegerStepMulSg
  have hDoubleSumGEq : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, sum_blocks_eq_sum_range_mul, sum_range_add_eq_sum_Ico, Ioc_neg_eq_Ico_add_one]
    symm
    apply sum_Ico_extend_of_zero_outside
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact ExpansionMatrix.frobeniusFamilyScore_step_eq_zero_outside hIntegerStepMulSg x (by push_cast at hx ⊢; omega)
  have hSumZEqNegSum : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.negativeDegreeIntegral (E.z v) := by
    simp only [hDataZ]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [ExpansionMatrix.height_eq_neg_sum_scores (E.fin v) (hm v), neg_neg]
    set stepValue : ℤ → ℝ := fun x => h.normalizedDegreeScore ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.normalizedDegreeScore ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), stepValue (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => stepValue (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, sum_blocks_eq_sum_range_mul, sum_range_add_eq_sum_Ico, Ioc_neg_eq_Ico_add_one]
    symm
    apply sum_Ico_extend_of_zero_outside
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact ExpansionMatrix.frobeniusFamilyScore_step_eq_zero_outside (hm v) x (by push_cast at hx ⊢; omega)
  have hSumASubBEq : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [ExpansionMatrix.jointVertexSub_neg_eq_top E hm, h.score_top]
  have hBAtMAddThreeNonpos : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.frobeniusFamilyScore_nonpos _ (ExpansionMatrix.jointVertexSub_generated E s _ _)
  have hSumASubBSubBound : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← hDoubleSumGEq]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := hASubErrorLeSumAddB (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have hSumZSubBound : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      cR * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (cR * sg * logSigma) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        cR * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - cR * sg * logSigma ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have hSumShiftDiffLeFive : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := sum_shift_five_diff_le_five w (fun j => FiniteRankModel.dim_nonneg _) (fun j => ExpansionMatrix.dim_sub_unit_le_one _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have hLogSigma2 : 0 ≤ logSigma := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast hOneLeSg
    linarith
  have hc1 : c1 ≤ 4 * sg * logSigma := clog_linear_mul_log_two_le hOneLeSg
  have hSgMulLogSigmaNonneg : 0 ≤ (sg : ℝ) * logSigma := mul_nonneg (Nat.cast_nonneg _) hLogSigma2
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have hScaledCFMulCOneLe : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * logSigma)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have hScaledShiftSumBound : cR * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ cR * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left hSumShiftDiffLeFive (by positivity)
  have hMAddTwoSgLogNonneg : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * logSigma) := mul_nonneg (by positivity) hSgMulLogSigmaNonneg
  have hFiveCRScaledLe : 5 * cR * ((sg : ℝ) ^ 2 * L2) ≤ supportedSet * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have hCombinedCoeffScaledLe : (2 * cR + 8 * cF) * ((m + 2) * ((sg : ℝ) * logSigma)) ≤ supportedSet * ((m + 2) * ((sg : ℝ) * logSigma)) :=
    mul_le_mul_of_nonneg_right (by linarith) hMAddTwoSgLogNonneg
  rw [hD]
  push_cast at hScaledCFMulCOneLe hSumASubBSubBound hSumZSubBound ⊢
  nlinarith [hSumASubBSubBound, hSumZSubBound, hSumASubBEq, ha0, hBAtMAddThreeNonpos, hSumZEqNegSum, hScaledCFMulCOneLe, hScaledShiftSumBound, hSgMulLogSigmaNonneg, hFiveCRScaledLe, hCombinedCoeffScaledLe]

end AdaptedSectionFiniteness
end ZeroEstimates.Field
