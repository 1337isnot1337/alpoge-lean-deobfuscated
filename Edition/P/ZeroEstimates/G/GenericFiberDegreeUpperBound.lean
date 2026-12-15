/- Reading edition
Bounds the degree of the generic fiber at (0, 1) for adapted integral support data by the
sum of component degrees plus explicit logarithmic error terms depending on step scales,
height bound, and integer-step range.
-/

module

public import P.ZeroEstimates.F.FiltrationStepTransitionMatrixAndEval
public import P.ZeroEstimates.S.SupportIntersectionDimensionBounds
public import P.ZeroEstimates.M.MonomialComapsOfIntegralSupport
public import P.ZeroEstimates.I.IntegerStepSupportAndTelescopingBounds
public import P.Auxiliary.A.AsymptoticVolumeOfMatrixFamilies
public import P.ZeroEstimates.I.InjectiveMatrixDegreeDifferenceBound
public import P.ZeroEstimates.C.CoordinateSplitCellDegrees

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem degree_genericFiber_bound {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1))
    {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) {m : ℕ}
    (hm : ∀ v, LocalModels.IsIntegerStep (E.z v) (m * s v)) :
    d.D (E.eval2 (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
      80 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) := by
  classical
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have hOneLeSg : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, LocalModels.IsIntegerStep (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.eval2 (0, 1) with hF
  have hFProperty : A.isFiniteBasic F := genericFiber_isFiniteBasic E
  have hFIntegerStep : LocalModels.IsIntegerStep F (m * sg) := genericFiber_isIntegerStep E h₀ hm
  set g : ℤ → ℝ := fun j => d.deg (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => d.deg (jointVertexSub E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => d.deg (jointVertexSub E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with hDataZ
  set w : ℤ → ℝ := fun j => FiniteRankModel.size2 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set logSigma := Real.log (24 * (sg : ℝ)) with hLogSigma2
  have hASubLeSumAddB : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := joint_vertex_score_le_steps_add_tail d E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - 12 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - 36 * sg * logSigma ≤
      a (n + 1) := fun n => frobenius_score_step_lower_bound d hk E h₀ hW n
  have hD : d.D F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := degree_eq_neg_sum_step_degrees2 d hFProperty hFIntegerStep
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
      exact deg_step_eq_zero_outside_radius d hFIntegerStep x (by push_cast at hx ⊢; omega)
  have hSumZEqNegSumD : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, d.D (E.z v) := by
    simp only [hDataZ]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_eq_neg_sum_step_degrees2 d (E.fin v) (hm v), neg_neg]
    set stepDegree : ℤ → ℝ := fun x => d.deg ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        d.deg ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), stepDegree (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => stepDegree (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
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
      exact deg_step_eq_zero_outside_radius d (hm v) x (by push_cast at hx ⊢; omega)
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
    rw [jointVertexSub_neg_eq_top E hm, d.deg_top]
  have hBEndNonpos : b ((m + 3 : ℕ) : ℤ) ≤ 0 := d.nonpos _ (jointVertexSub_generated E s _ _)
  have hSumASubBSubBound : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * c1 ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← hDoubleSumGEq]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := hASubLeSumAddB (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have hSumZSubBound : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (36 * sg * logSigma) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        12 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - 36 * sg * logSigma ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have hSumShiftDiffLeFive : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h := sum_shift_five_diff_le_five w (fun j => FiniteRankModel.dim_nonneg _) (fun j => ?_) (-(m : ℤ) - 3) (2 * m + 3)
    · calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
            apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
        _ ≤ 5 := h
    · calc w j ≤ FiniteRankModel.size2 (⊤ : A.M.Sub Unit) := FiniteRankModel.dim_mono le_top
        _ = 1 := by rw [ConeMatrices.dim_top A Unit]; simp
  have hL2 : 0 ≤ L2 := by
    rcases Nat.eq_zero_or_pos E.H with h | h
    · simp [hL2, h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ E.H := by exact_mod_cast h
      linarith
  have hLogSigma2 : 0 ≤ logSigma := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast hOneLeSg
    linarith
  have hc1 : c1 ≤ 4 * sg * logSigma := clog_linear_mul_log_two_le hOneLeSg
  have hSgMulLogSigmaNonneg : 0 ≤ (sg : ℝ) * logSigma := mul_nonneg (Nat.cast_nonneg _) hLogSigma2
  have hScaledCOneBound : ((2 * m + 4 : ℕ) : ℝ) * c1 ≤ ((2 * m + 4 : ℕ) : ℝ) * (4 * sg * logSigma) :=
    mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
  have hWeightedDiffSumBound : 12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ 12 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left hSumShiftDiffLeFive (by positivity)
  rw [hD]
  push_cast at hScaledCOneBound hSumASubBSubBound hSumZSubBound ⊢
  nlinarith [hSumASubBSubBound, hSumZSubBound, hSumASubBEq, ha0, hBEndNonpos, hSumZEqNegSumD, hScaledCOneBound, hWeightedDiffSumBound, hSgMulLogSigmaNonneg]

end ZeroEstimates
