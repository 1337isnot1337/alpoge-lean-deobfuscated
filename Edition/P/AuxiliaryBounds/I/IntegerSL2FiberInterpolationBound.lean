/- Reading edition
Integer-matrix analogue bounding the distance between a reduced point and a fibre
interpolation for determinant-one matrices with bounded heights and nonzero off-diagonal
entries.
-/

module
public import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.ZeroEstimates.G.GenericFiberDegreeUpperBoundPart2
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
public import P.AuxiliaryBounds.I.IntegerRowRootsAndHeightBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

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

set_option maxHeartbeats 800000 in
open Classical in
theorem fiber_interp_dist_bound (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) (hLogBound28 : Real.log Hn ≤ S) (hoff : ∀ v, mappedLift v 0 1 ≠ 0)
    {u : A.M.F} (hFiniteU : A.isFiniteBasic u) {bound16 : ℝ} (hu : IsBoundedBy u bound16) {t ρ₀ : ℝ} (ht : 1 ≤ t) (hOneLeRho11 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (hStepSandwich : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (bound16 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
        (LocalModels.point2 s).1 = 0 → ∀ z : OnePoint (algClosureZMod P) → (A.res P).M.F,
          dist (A.restrictValue P w) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hRNonneg : 0 ≤ R := RowRootEstimates.bound_nonneg_of_mass_one (mass_sub_eq_one A) (hy ⟨0, hk⟩).range
  have hBaseNonneg : 0 ≤ bound16 := RowRootEstimates.bound_nonneg_of_mass_one (mass_sub_eq_one A) hu
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with hRPrimeDef2
  have hRAddTwoLe : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [hRPrimeDef2]
    push_cast
    linarith
  have hRPrimeLeRAddThree : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hRNonneg
    rw [hRPrimeDef2]
    push_cast
    linarith
  choose z hZFinite2 hZBounded2 hDLe17 hVertexBound hLeTwo2 hPointwiseBounds using
    fun v => exists_discrete_interleaved_approx hA (hy v) one_pos hRAddTwoLe
  simp only [mul_one] at hVertexBound hLeTwo2 hPointwiseBounds
  unfold IsInterleaved at hPointwiseBounds
  have hzint : ∀ v, LocalModels.IsIntegerStep (z v) R' := fun v => RowRootEstimates.isIntegerStep_of_discreteBounded (hZBounded2 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => RowRootEstimates.firstRowRoot (mappedLift v) with hBranchDef
  have hnd : ∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0 := fun v => RowRootEstimates.first_row_vanishes_at_root (mappedLift v)
  have hNdInj : Function.Injective nd := RowRootEstimates.first_row_root_injective hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with hZDef
  have hZAtNode : ∀ v, Z (nd v) = z v := fun v => by simp only [hZDef, Function.leftInverse_invFun hNdInj v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with hsZeroDef
  have hBasePointEq : LocalModels.point2 s₀ = (0, 1) := rfl
  have hFirstCoordNeZero : ∀ v, mappedLift v 0 0 * (0, 1).1 + mappedLift v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨hFiniteBasic, hFBounded, hBasicBound2, reductionDefect, hDefectSpec, hDefectControl, hExtensionEstimate⟩ :=
    reduction_vectorJet_dist_sq_le (p := (0, 1)) hA mappedLift hDetOne5 hap hH (by simp [isCoprime_zero_left]) hFirstCoordNeZero nd hnd Z
      (fun v => by rw [hZAtNode]; exact hZFinite2 v) (fun v => by rw [hZAtNode]; exact hzint v) s₀ (by simp [hBasePointEq])
  set F := vectorJet nd Z R' s₀ with hFEq5
  let E : A.IntegralSupportData k :=
    { g := fun v => intMatrixCast ℚ (mappedLift v)
      det := fun v => by
        have h := hDetOne5 v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((mappedLift v 0 0 : ℚ) * mappedLift v 1 1 - mappedLift v 0 1 * mappedLift v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      pairwise_first_rows_independent := fun v w hvw => by
        change ((mappedLift v 0 0 : ℚ) * mappedLift w 0 1) ≠ mappedLift v 0 1 * mappedLift w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      mappedLift := mappedLift
      cast := fun _ => rfl
      one := hDetOne5
      fin := hZFinite2
      H := Hn
      bound := hH }
  have hEAtZeroOne : E.IsAdapted (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (mappedLift v 0 0 : ℚ) * 0 + (mappedLift v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.eval2 (0, 1) := by
    rw [hFEq5]
    unfold vectorJet
    rw [truncatedSupportFiber_eq_filtration E.toData2 _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (hZAtNode v).symm)
      (fun v => le_rfl) s₀, hBasePointEq]
    exact E.toData2.supportFiltration_eval_of_adapted hEAtZeroOne
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with htPrimeDef3
  have hCastTEq : (t' : ℝ) = t := rfl
  have hScaleNeZero : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [hCastTEq, NNReal.coe_zero] at this
    linarith
  have hTPos : 0 < t := by linarith
  set nCut : ℕ := ⌈t * ρ₀⌉₊ + 2 with hCutDef
  have hNCutLower : t * ρ₀ + 2 ≤ (nCut : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [hCutDef]
    push_cast
    linarith
  have hNCutUpper : (nCut : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [hCutDef]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht hOneLeRho11
    linarith
  have hSmulStep : ∀ a, (t' • u).step a = u.step (a / t) := fun a => Filtration2.smul_step_of_ne_zero hScaleNeZero u a
  have hlo : ∀ v a, ((t' • u).translate2 (-(nCut : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [Filtration2.step_translate, hSmulStep]
    refine le_trans (u.anti ?_) (le_trans (hStepSandwich v (a + 2)).1 ((hPointwiseBounds v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) hTPos.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).translate2 (nCut : ℝ)).step a := by
    intro v a
    rw [Filtration2.step_translate, hSmulStep]
    refine le_trans ((hPointwiseBounds v) a).2 (le_trans (hStepSandwich v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hTPos.le
  have hMainStep := generic_fiber_D_le_sum_add_error d hk E hEAtZeroOne (u := t' • u) (R := t * bound16) (ρ := nCut) (by rw [hCutDef]; omega)
    (hFiniteU.smul t') (hu.smul t') hlo hhi
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn4
  have hOneLeNCut : (1 : ℝ) ≤ nCut := by linarith [mul_pos hTPos (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (bound16 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine hMainStep.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => hDLe17 v
    have hKNCutLe : (k : ℝ) * nCut ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * nCut ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left hNCutUpper hKPos.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * nCut) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * nCut) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * nCut) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * nCut := by positivity
        calc ((k : ℝ) * nCut) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 hKNCutLe 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * bound16 + 4 * nCut) * Real.log (24 * k * nCut) ≤
        80 * (k * t) * (bound16 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * nCut := by positivity
      have hLogLe : Real.log (24 * k * nCut) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have hLogNonneg : 0 ≤ Real.log (24 * k * nCut) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) hOneLeNCut
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * bound16 + 4 * nCut) := by positivity
      have hb : (k : ℝ) * (t * bound16 + 4 * nCut) ≤ k * t * (bound16 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * bound16 + 4 * nCut) * Real.log (24 * k * nCut)
          = 80 * ((k : ℝ) * (t * bound16 + 4 * nCut)) * Real.log (24 * k * nCut) := by ring
        _ ≤ 80 * (k * t * (bound16 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) hLogLe hLogNonneg (by positivity)
        _ = 80 * (k * t) * (bound16 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have hAbsFirstMomentLe : |F.mean2| ≤ 2 * k := by
    rw [hBasicBound2]
    calc |∑ v, (Z (nd v)).mean2| ≤ ∑ v, |(Z (nd v)).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [hZAtNode]; exact hLeTwo2 v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, IsBoundedBy x r → r ≤ r' → IsBoundedBy x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have hKMulRadiusLe : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left hRPrimeLeRAddThree hKPos.le
  refine ⟨F.center2, ⟨hFiniteBasic.translate2 _, Filtration2.degree_truncation (mass_sub_eq_one A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (hFBounded.translate2 (-F.mean2)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.center2 = d.D F := by simpa [Filtration2.center2] using d.D_smul_translate 1 (-F.mean2) F
    rw [hc]
    exact hDF
  set distinctPairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun pair5 => pair5.1 ≠ pair5.2) with hBlockEstimate2
  set cr : Fin k × Fin k → ℤ := fun pair5 => mappedLift pair5.1 0 0 * mappedLift pair5.2 0 1 - mappedLift pair5.1 0 1 * mappedLift pair5.2 0 0 with hUpper2
  have hm1 := PrimeWeights2.forMostGoodPrimes_finset_conj ω distinctPairs (fun pair5 => Real.log |(cr pair5 : ℝ)| / ω.Λ)
    (fun pair5 P => ¬ ((P : ℕ) : ℤ) ∣ cr pair5)
    fun pair5 hvw => RowRootEstimates.forMostGoodPrimes_not_dvd ω (hap (Finset.mem_filter.1 hvw).2)
  have hFirstEst := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun v => Real.log |(mappedLift v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 1) fun v _ => RowRootEstimates.forMostGoodPrimes_not_dvd ω (hoff v)
  have hRadiusPos : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with hKEq
  have hK : 0 < K := by positivity
  have hSecondEst := PrimeWeights2.forMost_lt_of_weighted_log_sum ω reductionDefect hDefectSpec hK (hDefectControl ω.S)
  have hm := PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm1 hFirstEst) hSecondEst
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hm ?_ ?_
  · have hKLeS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hKPos.le hRNonneg]
    have hKMulRadiusLeS : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have hSqLeSeventh : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hCubeLeSeventh : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ pair5 ∈ distinctPairs, Real.log |(cr pair5 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply RowRootEstimates.div_scale_le_third hS hδ hΛ
      have hcard : (distinctPairs.card : ℝ) ≤ S ^ 2 := by
        have h1 : distinctPairs.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (distinctPairs.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ pair5 ∈ distinctPairs, Real.log |(cr pair5 : ℝ)| ≤ ∑ pair5 ∈ distinctPairs, (1 + 2 * S) :=
            Finset.sum_le_sum fun pair5 hvw =>
              (RowRootEstimates.log_abs_row_det_le hOneLeHn4 (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = distinctPairs.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(mappedLift v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply RowRootEstimates.div_scale_le_third hS hδ hΛ
      calc ∑ v, Real.log |(mappedLift v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (RowRootEstimates.log_abs_entry_le_log_height (hH v) (hoff v)).trans hLogBound28
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right hKLeS hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [hZAtNode]
      exact (Finset.sum_le_sum fun v _ => hDLe17 v).trans hB
    have hKMulRadiusPos : (0 : ℝ) < k * R' := mul_pos hKPos hRadiusPos
    have hLogProductNonneg : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) hKMulRadiusPos.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos hKMulRadiusPos
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hKMulRadiusPos.le hKMulRadiusLeS 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL hLogProductNonneg (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have hHundredSLe : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have hMainEst := RowRootEstimates.scaled_error_le_third hS hδ hΛ hKMulRadiusPos hKMulRadiusLeS hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, hPowLe⟩ newNodes hinj hHeightLe s hs hs1 orthoCenter
    have hDetNotDvd : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have hNotDvdEval : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * (0, 1).1 + mappedLift v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set extendedMap : OnePoint (algClosureZMod P) → (A.res P).M.F := fun x => A.restrictValue P (z (Function.invFun newNodes x))
      with hInterpDef
    have hExtendNodes : ∀ v, extendedMap (newNodes v) = A.restrictValue P (Z (nd v)) := fun v => by
      simp only [hInterpDef, Function.leftInverse_invFun hinj v, hZAtNode]
    have hApproxStep := hExtensionEstimate P hDetNotDvd hNotDvdEval newNodes hHeightLe extendedMap hExtendNodes s (by simp [hs1])
    have hint : supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) extendedMap s = vectorJet newNodes extendedMap R' s := by
      unfold vectorJet
      refine supportFiberLimit_eq_truncated (P : ℕ) _ extendedMap s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hExtendNodes, hZAtNode]
      exact ArithmeticModel.bounded_by_reduce P (hzint v)
    have hDistFirstLe : dist (A.restrictValue P F) (vectorJet newNodes extendedMap R' s) ≤ δ := by
      have hlt : 4 * k * R' * reductionDefect P < δ ^ 2 := by
        have h := hPowLe
        rw [hKEq, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hDeltaPos.le two_ne_zero
      linarith
    set G := supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) orthoCenter s with hGEq2
    have hDistSecondLe : dist (vectorJet newNodes extendedMap R' s) G ≤ ∑ v, dist (A.restrictValue P (y v)) (orthoCenter (newNodes v)) + 2 * k := by
      rw [← hint]
      refine (dist_supportFiberLimit_le (P : ℕ) _ extendedMap orthoCenter s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (extendedMap (newNodes v)) (orthoCenter (newNodes v)) ≤ ∑ v, (dist (A.restrictValue P (y v)) (orthoCenter (newNodes v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [hExtendNodes, hZAtNode]
            have h1 := lipschitz_reduce P (z v) (y v)
            have h2 := dist_triangle (A.restrictValue P (z v)) (A.restrictValue P (y v)) (orthoCenter (newNodes v))
            linarith [hVertexBound v]
        _ = ∑ v, dist (A.restrictValue P (y v)) (orthoCenter (newNodes v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have hFirstMomentSum : G.mean2 = ∑ v, (orthoCenter (newNodes v)).mean2 := by
      rw [hGEq2, firstMoment_supportFiberLimit, Finset.sum_image fun v _ w _ h => hinj h]
    have hMassOne : mass2 ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.reduce_centered]
    calc dist (A.restrictValue P F).center2 G ≤ dist (A.restrictValue P F).center2 G.center2 + dist G.center2 G := dist_triangle _ _ _
      _ ≤ dist (A.restrictValue P F) G + |G.mean2| :=
          add_le_add (Filtration2.dist_truncation_le hMassOne _ _) (le_of_eq (Lift.dist_centered_eq_abs_first_moment hMassOne G))
      _ ≤ dist (A.restrictValue P F) (vectorJet newNodes extendedMap R' s) + dist (vectorJet newNodes extendedMap R' s) G + |G.mean2| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [hFirstMomentSum]
          linarith

end ZeroEstimates
