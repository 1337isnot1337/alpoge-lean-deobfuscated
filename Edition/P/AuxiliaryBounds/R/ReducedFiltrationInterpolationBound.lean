/- Reading edition
Bounds the distance between a reduced filtration and a sampled fibre interpolation over
the algebraic closure of 𝔽_P, using unimodular integer matrices of bounded height with
pairwise distinct projective images.
-/

module
public import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
import P.Auxiliary.S.SectionFiltrationFromData
import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.Auxiliary.S.SectionDegreeAndReductionEstimates
import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

open Classical in
theorem dist_reduce_supportFiberLimit_le (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0)
    (hOneLeHn8 : 1 ≤ Hn) (hLogBound28 : Real.log Hn ≤ S) (hHeightLeLog : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
        (LocalModels.point2 s).1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s).2 * (p.1 : algClosureZMod P) → ∀ z : OnePoint (algClosureZMod P) → (A.res P).M.F,
          dist (A.restrictValue P w) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
  classical
  have hUnitSubEqOne : mass2 (A.M.Sub Unit) = 1 := mass_sub_eq_one A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have hPairNeZero : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have hKRPrimeLe : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have hSizePos2 : 0 ≤ R := (hy ⟨0, hk⟩).range.radius_nonneg2 hUnitSubEqOne
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one hSizePos2
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have hApproxExists : ∀ v, ∃ w : A.M.F, A.isFiniteBasic w ∧ IsDiscreteBounded w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.mean2| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.discretize hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose localPart hFinite7 hStepSpec5 hBoundLe8 hDist11 hTermLeTwo using hApproxExists
  have hint : ∀ v, LocalModels.IsIntegerStep (localPart v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := hStepSpec5 v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hDetOne : ∀ v, (intMatrixCast ℚ (mappedLift v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (mappedLift v)
    rw [RingHom.mapMatrix_apply, hDetOne5 v] at h1
    simpa [intMatrixCast] using h1.symm
  obtain ⟨E, hZEq, hMappedLiftEq, hDataEq, hBounds, hTowerLe⟩ : ∃ E : ArithmeticModel.IntegralSupportData A k, (∀ v, E.z v = localPart v) ∧ E.mappedLift = mappedLift ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = intMatrixCast ℚ (mappedLift v) :=
    ⟨{ g := fun v => intMatrixCast ℚ (mappedLift v)
       det := fun v => by rw [hDetOne v]; exact one_ne_zero
       pairwise_first_rows_independent := fun v w hvw h => hap hvw (by
         have h2 : ((mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [intMatrixCast, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := localPart
       R := fun _ => R'
       int := hint
       mappedLift := mappedLift
       cast := fun _ => rfl
       one := hDetOne5
       fin := hFinite7
       H := Hn
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hDiscValid : E.IsAdapted (intPairToRat p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [intPairToRat, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hPairNeZero ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [LocalModels.Data2.ratio_scalar_descends, hTowerLe, intMatrixCast, intPairToRat] using h0
      exact_mod_cast h2
  set F := E.eval2 (intPairToRat p) with hF
  have hFBasic : A.isFiniteBasic F := ArithmeticModel.finite_basic_data_fiber E.toData2 (fun v => by rw [show E.toData2.z v = localPart v from hZEq v]; exact hFinite7 v) (intPairToRat p)
  have hFRadius : IsBoundedBy F E.degree2 := Lift.bounded_of_integerStep2 (IntegralEvaluation.supportFiltration_eval_boundedBy E hDiscValid)
  have hFirstMomentEq : F.mean2 = ∑ v, (localPart v).mean2 := by
    rw [hF, IntegralEvaluation.supportFiltration_degree_eq_sum E hDiscValid]; simp only [hZEq]
  have hTotalRadiusEq : (E.degree2 : ℝ) = k * R' := by simp [LocalModels.Data2.degree2, hBounds]
  have hAbsFirstMomentLe : |F.mean2| ≤ 2 * k := by
    rw [hFirstMomentEq]
    calc |∑ v, (localPart v).mean2| ≤ ∑ v, |(localPart v).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => hTermLeTwo v
      _ = 2 * k := by simp [mul_comm]
  have hFDegree := hA.evaluationDegree E p hp hDiscValid
  have hSumDLe : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [hZEq v]; exact hBoundLe8 v
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hRadiusLeS : (E.degree2 : ℝ) ≤ S := by rw [hTotalRadiusEq]; linarith
  have hw := IsRat.center2 hA hFBasic hFRadius
  have hNonnegOrZero : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.radius_nonneg2 hUnitSubEqOne; positivity)
  have hHnPos : (0 : ℝ) < Hn := by exact_mod_cast hOneLeHn8
  have hHnOne : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn8
  have hDFBound : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.degree2 : ℝ) = 0 := by rw [hTotalRadiusEq]; simp
      simp only [h0] at hFDegree
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hFDegree ⊢
      linarith
    · have hSizePos2 : 0 ≤ R := (hy ⟨0, hk⟩).range.radius_nonneg2 hUnitSubEqOne
      have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hTwoLeR : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have hTwoLeRadius : (2 : ℝ) ≤ E.degree2 := by rw [hTotalRadiusEq]; nlinarith only [hOneLeK, hTwoLeR]
      have hThreeLe : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [hOneLeK, hSizePos2]
      have hRadiusLe : (E.degree2 : ℝ) ≤ k * (R + 3) := by rw [hTotalRadiusEq]; exact hKRPrimeLe
      have hOneLeArg : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have hLogNonneg2 : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg hOneLeArg
      have hLogHnLe : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log hHnPos (by nlinarith only [hHnOne, hThreeLe])
      have hLogRadiusLe : Real.log (2 * Hn * E.degree2) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.degree2 : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ hRadiusNonneg hRadiusLe 2
      have hRadiusSqHt : (E.degree2 : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have hHtLe : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := hHeightLeLog.trans hLogHnLe
        calc (E.degree2 : ℝ) ^ 2 * ht p ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left hHtLe (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq hLogNonneg2
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.degree2 := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.degree2 := by gcongr
      have hRadiusLogBound : (E.degree2 : ℝ) ^ 2 * Real.log (2 * Hn * E.degree2) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq hLogRadiusLe (Real.log_nonneg h1x) (sq_nonneg _)
      have hRhsNonneg : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [hDataEq] at hFDegree
      linarith only [hFDegree, hSumDLe, hRadiusSqHt, hRadiusLogBound, hRhsNonneg]
  refine ⟨F.center2, hw.mono (by rw [hTotalRadiusEq]; linarith) hDFBound, ?_⟩
  obtain ⟨reductionDefect, hDefectNonneg, hReductionAux, hGoodReduction⟩ := hA.goodReduction E
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.degree2 * (∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) with hX
  have hXLe : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have hLogBound28 : Real.log (2 * E.H * E.degree2) ≤ 3 * S := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.degree2) = Real.log 2 + Real.log E.H + Real.log E.degree2 := by
          have hHPos : (0 : ℝ) < E.H := by rw [hDataEq]; exact hHnPos
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hHPos.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.degree2 ≤ E.degree2 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [hDataEq]; exact hLogBound28
        linarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.degree2 := by
          have : 0 < E.degree2 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [hDataEq]; exact hHnOne
        nlinarith
    have hSumLogLe : ∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.degree2 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hRadiusNonneg hRadiusLeS 2
      have h2 : (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 hLogBound28 hLogNonneg (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [hSumDLe, hB, h2, h3]
    have hRhsNonneg2 : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.degree2 * (∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := rfl
      _ ≤ 2 * E.degree2 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left hSumLogLe (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.degree2 * reductionDefect P / δ ^ 2
  have hfNonneg : ∀ P, 0 ≤ f P := fun P => by have := hDefectNonneg P; positivity
  have hSumFLogLe : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.degree2 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.degree2 / δ ^ 2 * ∑ P ∈ ω.S, reductionDefect P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.degree2 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hReductionAux ω.S) (by positivity)
      _ = 16 * E.degree2 * X / δ ^ 2 := by ring
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω f hfNonneg (K := 1) one_pos hSumFLogLe)
    (scaled_error_div_lambda_le_delta hS hδ hRadiusNonneg hRadiusLeS hXLe hΛ) ?_
  intro P _ hfP nd hinj hnd s hs hSAux z
  have hDefectLt : 4 * (E.degree2 : ℝ) * reductionDefect P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.degree2 : ℝ) * reductionDefect P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have hLiftNeZero : ∀ v, ((mappedLift v 0 0 : ℤ) : algClosureZMod P) ≠ 0 ∨ ((mappedLift v 0 1 : ℤ) : algClosureZMod P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : algClosureZMod P)) ((Matrix.det_fin_two (mappedLift v)).symm.trans (hDetOne5 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := exists_smul_of_cross_mul_eq (hPairNeZero (algClosureZMod P)) hSAux
  have hEvalNeZero : ∀ v, evalFirstRow (mappedLift v) ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, eq_of_common_linear_relation (hLiftNeZero v) (hnd v) ?_⟩
    rw [hcs]
    simp only [evalFirstRow, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have hDetNotDvd : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 : ℤ) : algClosureZMod P) = 0 :=
      (CharP.intCast_eq_zero_iff (algClosureZMod P) P _).2 hdvd
    push_cast at hm
    apply eq_of_common_linear_relation (hLiftNeZero v) (hnd v)
    have hw := hnd w
    simp only [evalFirstRow] at hw
    rcases hLiftNeZero w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((mappedLift v 0 0 : ℤ) : algClosureZMod P) * hw - (LocalModels.point2 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (LocalModels.point2 (nd w)).1 * hm + ((mappedLift v 0 1 : ℤ) : algClosureZMod P) * hw
  obtain ⟨E', hReductionSpec⟩ := E.exists_reduction_of_distinct_rows_mod P (by rw [hMappedLiftEq]; exact hDetNotDvd)
  have hAdapted : E'.IsAdapted ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hPairNeZero (algClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := hEvalNeZero v
      simpa [LocalModels.Data2.ratio_scalar_descends, hReductionSpec.1 v, hMappedLiftEq, intMatrixCast, evalFirstRow] using this
  have hDistFiberLt : dist (A.restrictValue P F) (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) < δ / 2 := by
    have h := (hGoodReduction P E' hReductionSpec).2 p hAdapted
    have h0 := dist_nonneg (x := A.restrictValue P F) (y := E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)))
    nlinarith only [h, h0, hDefectLt, hDeltaPos]
  let z' : OnePoint (algClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.restrictValue P (localPart h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.restrictValue P (localPart v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have hFiberLimitEq : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    rw [supportFiberLimit_eq_filtration (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, support_generic_fiber_smul E' _ hc0, support_generic_fiber_of_adapted E' hAdapted]
    · have := hnd v
      simpa [LocalModels.Data2.ratio_scalar_descends, hReductionSpec.1 v, hMappedLiftEq, intMatrixCast, evalFirstRow] using this
    · rw [hReductionSpec.2.1 v, hz' v, hZEq v]
  have hSubUnitEqOne : mass2 ((A.res P).M.Sub Unit) = 1 := ForwardStep.mass_eq_one (A.res P)
  have hGH : dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.restrictValue P (y v)) (z (nd v)) + 2) := by
    calc dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hFiberLimitEq]; exact hDistFiberLt.le
          · exact dist_supportFiberLimit_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.restrictValue P (localPart v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.restrictValue P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.restrictValue P (localPart v)) (z (nd v))
              ≤ dist (A.restrictValue P (localPart v)) (A.restrictValue P (y v)) + dist (A.restrictValue P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.restrictValue P (y v)) (z (nd v)) := by
                gcongr
                exact (lipschitz_reduce P _ _).trans (hDist11 v)
            _ = dist (A.restrictValue P (y v)) (z (nd v)) + 2 := by ring
  have hFirstMomentEq2 : (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2 = ∑ v, (z (nd v)).mean2 := by
    rw [firstMoment_supportFiberLimit (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have hDistCenteredLe : dist (A.restrictValue P F).center2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2| := by
    set G := A.restrictValue P F
    set H := supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s
    have h1 := Filtration2.dist_sq_eq_truncation_add_degree hSubUnitEqOne G.center2 H
    rw [Filtration2.truncation_idempotent hSubUnitEqOne, Filtration2.degree_truncation hSubUnitEqOne] at h1
    have h2 := Filtration2.dist_truncation_le hSubUnitEqOne G H
    have h3 := dist_nonneg (x := G.center2) (y := H.center2)
    have h4 := dist_nonneg (x := G.center2) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have hAbsMomentNonneg := abs_nonneg H.mean2
    have h7 := sq_abs H.mean2
    have hb2 : dist G.center2 H.center2 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have hDistSqLe : dist G.center2 H ^ 2 ≤ (dist G H + |H.mean2|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, hAbsMomentNonneg]
    nlinarith only [hDistSqLe, h4, h5, hAbsMomentNonneg]
  calc dist (A.restrictValue P F.center2) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.restrictValue P F).center2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.reduce_centered]
    _ ≤ dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2| := hDistCenteredLe
    _ ≤ δ / 2 + ∑ v, (dist (A.restrictValue P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).mean2| := by
        rw [hFirstMomentEq2] at *
        linarith
    _ ≤ ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ZeroEstimates
