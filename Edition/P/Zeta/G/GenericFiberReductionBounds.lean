/- Reading edition
Bounds the reduction distance between a generic fiber and its support fiber limit, proves
non-divisibility for most good primes at admissible points, and verifies supporting
rational parameter inequalities.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
public import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
public import P.ZeroEstimates.P.ProjectiveRowZerosAndPrimeExclusions
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FiberTransferBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

set_option maxHeartbeats 800000 in
open Classical in
theorem reduceFiltration_genericFiber_dist_le {A : ArithmeticModel} {d : DegreeTheory A} (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {δ ε : ℝ}
    (hDeltaLower3 : 0 < δ) {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn3 : 1 ≤ Hn)
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, LocalModels.IsIntegerStep (y v) R) (hfin : ∀ v, A.isFiniteBasic (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (hProductBound24 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.ForMostGoodPrimes ε fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
      (LocalModels.point2 s).1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s).2 * (p.1 : algClosureZMod P) → ∀ z : OnePoint (algClosureZMod P) → (A.res P).M.F,
        dist (A.restrictValue P ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hint).supportFiltration.eval2 ((p.1 : ℚ), (p.2 : ℚ))))
          (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) := by
  classical
  have hPairNeZero : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := integerExpansionData mappedLift hDetOne5 hap y R hint hfin Hn hH with hE
  have hEF : (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hint).supportFiltration.eval2 ((p.1 : ℚ), (p.2 : ℚ)) = E.eval2 (intPairToRat p) :=
    fiber_eq_of_proportional _ (castPair_ne_zero 0 zero_ne_one hp) (isAdapted_of_coprime_off_rows hDetOne5 hap hp hoff y R hint) (by simp only [intPairToRat]; ring)
  have hTotalRadiusEq : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq mappedLift hDetOne5 hap y R hint
  have hZEqY : ∀ v, E.z v = y v := fun _ => rfl
  have hMappedLiftEq : E.mappedLift = mappedLift := rfl
  have hHEqHn : E.H = Hn := rfl
  obtain ⟨reductionDefect, hDefectNonneg, hReductionAux, hGoodReduction⟩ := hA.goodReduction E
  have hKMulRNonneg : (0 : ℝ) ≤ k * R := by positivity
  have hLogHeightRadiusNonneg : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le hKMulRNonneg with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn3
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.degree2 * reductionDefect P / δ ^ 2
  have hfNonneg : ∀ P, 0 ≤ f P := fun P => by have := hDefectNonneg P; positivity
  have hWeightedLogSumLe : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := hReductionAux ω.S
    have hXE : 2 * (E.degree2 : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)) ≤ X := by
      rw [hTotalRadiusEq, hX]
      simp only [hZEqY, hHEqHn]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.degree2 / δ ^ 2 * ∑ P ∈ ω.S, reductionDefect P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.degree2 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [hTotalRadiusEq]; ring
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω f hfNonneg (K := 1) one_pos hWeightedLogSumLe) hProductBound24 ?_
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
    push Not at hc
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
  have hFiberDistLtHalfDelta : dist (A.restrictValue P (E.eval2 (intPairToRat p))) (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) < δ / 2 := by
    have h := (hGoodReduction P E' hReductionSpec).2 p hAdapted
    have h0 := dist_nonneg (x := A.restrictValue P (E.eval2 (intPairToRat p))) (y := E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)))
    nlinarith only [h, h0, hDefectLt, hDeltaLower3]
  let z' : OnePoint (algClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.restrictValue P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.restrictValue P (y v) := by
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
    · rw [hReductionSpec.2.1 v, hz' v, hZEqY v]
  rw [hEF]
  calc dist (A.restrictValue P (E.eval2 (intPairToRat p))) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.restrictValue P (E.eval2 (intPairToRat p))) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [hFiberLimitEq]; exact hFiberDistLtHalfDelta.le
        · exact dist_supportFiberLimit_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem forMostGoodPrimes_not_dvd_diff_and_pt (ω : PrimeWeights2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hCoeffBound15 : admissiblePoint ν pt) {H : ℝ} (hOneLeH : 1 ≤ H) (hKLeH2 : (k : ℝ) ≤ H) (hNuAbsLe : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.ForMostGoodPrimes (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := hCoeffBound15.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have hFirstProdNeZero : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have hNTwoNe : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have hProdNeZero : N₁ * N₂ ≠ 0 := mul_ne_zero hFirstProdNeZero hNTwoNe
  have hLogAbsIntLeAbs : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hLogFirstProdLeSum : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => hLogAbsIntLeAbs _ (h1 v)
  have hLogSecondProdLeSum : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => hLogAbsIntLeAbs _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact hNuAbsLe v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (hNuAbsLe v) (hNuAbsLe v')
      _ = 2 * H := by ring
  have hLogProdLeFourHCube : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hFirstProdNeZero)) (abs_ne_zero.2 (by exact_mod_cast hNTwoNe))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ innerIndex : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ innerIndex : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul hKLeH2 hKLeH2 hKCastNonneg (by linarith)
      nlinarith
    linarith
  have hM := RangeBounds.forMostGoodPrimes_not_dvd ω hProdNeZero
  have hLambdaLower3 : 0 < ω.Λ := ω.lambda_pos2
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM (div_le_div_of_nonneg_right hLogProdLeFourHCube hLambdaLower3.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem shifted_error_sum_le_inv {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (hQNonneg : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hTLeG
  have hGPos6 : 0 < G := by linarith
  have hTPos4 : 0 < T := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hGPowPos : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos hGPos6 n
  have hLambdaLower3 : 0 < Λ := lt_of_lt_of_le (hGPowPos 100) hΛ
  have hQSqLe : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ hQNonneg hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have hQSqNonneg : 0 ≤ Q ^ 2 := sq_nonneg Q
  have hGPowSixLower : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have hBAddQSqTermLe : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with hLSign | hLSign
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) hQSqNonneg) hLSign
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := hGPowPos 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ hLambdaLower3 (by positivity)]
  have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos4.le hTLeG 2
  have hTwiceTLeTwiceG : 2 * T ≤ 2 * G := by linarith
  have hGPowSixtyFiveLower : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have hConstLeHundredPow : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := hGPowPos 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem four_mul_cube_div_le_inv_two_T {G T Λ H : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (hHNonneg : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hTLeG
  have hGPos6 : 0 < G := by linarith
  have hTPos4 : 0 < T := by linarith
  have hLambdaLower3 : 0 < Λ := lt_of_lt_of_le (pow_pos hGPos6 100) hΛ
  rw [div_le_div_iff₀ hLambdaLower3 (by positivity)]
  have hHCubeLeGCube : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hHNonneg (hH.trans hTLeG) 3
  have hEightLeGPow : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have hConstLeHundredPow : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos hGPos6 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end ZetaTheory.FiberTransferBounds
