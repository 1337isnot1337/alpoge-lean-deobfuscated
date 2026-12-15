/- Reading edition
Bounds the distance from a reduced centered generic fibre to a support fibre limit and
controls normalization error relative to a bounded filtration.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
import P.Auxiliary.S.SectionFiltrationFromData
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ReducedFibreApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

open Classical in
theorem dist_reduced_genericFiber_limit_le {A : ArithmeticModel} {d : DegreeTheory A} (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ}
    (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0)
    (hOneLeHn3 : 1 ≤ Hn) (hLogBound28 : Real.log Hn ≤ S) {nodeValue : Fin k → A.M.F} {R : ℕ}
    (hint : ∀ v, LocalModels.IsIntegerStep (nodeValue v) R) (hfin : ∀ v, A.isFiniteBasic (nodeValue v)) (hρ : (k : ℝ) * R ≤ S)
    (hB : ∑ v, d.D (nodeValue v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    A.isFiniteBasic ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p)) ∧
      IsBoundedBy ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p)) ((k : ℝ) * R) ∧
      ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p)).mean2 = ∑ v, (nodeValue v).mean2 ∧
      d.D ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p)) ≤ ∑ v, d.D (nodeValue v) + ((k : ℝ) * R) ^ 2 * ht p +
        2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
        (LocalModels.point2 s).1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s).2 * (p.1 : algClosureZMod P) → ∀ z : OnePoint (algClosureZMod P) → (A.res P).M.F,
          dist (A.restrictValue P ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p)).center2)
              (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.restrictValue P (nodeValue v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mean2| := by
  classical
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have hPairNeZero : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E : ArithmeticModel.IntegralSupportData A k := integerExpansionData mappedLift hDetOne5 hap nodeValue R hint hfin Hn hH with hE
  have hFE : (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap nodeValue R hint).eval2 (intPairToRat p) = E.eval2 (intPairToRat p) := rfl
  rw [hFE]
  have hDiscFactor : E.IsAdapted (intPairToRat p) := isAdapted_of_coprime_off_rows hDetOne5 hap hp hoff nodeValue R hint
  set F := E.eval2 (intPairToRat p) with hF
  have hRadiusEq : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq mappedLift hDetOne5 hap nodeValue R hint
  have hHnPos : (0 : ℝ) < Hn := by exact_mod_cast hOneLeHn3
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn3
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hRadiusLeS : (E.degree2 : ℝ) ≤ S := by rw [hRadiusEq]; exact hρ
  have hSumLe : ∑ v, d.D (E.z v) ≤ S := hB
  refine ⟨ArithmeticModel.finite_basic_data_fiber E.toData2 hfin (intPairToRat p), ?_, IntegralEvaluation.supportFiltration_degree_eq_sum E hDiscFactor, ?_, ?_⟩
  · have h := Lift.bounded_of_integerStep2 (IntegralEvaluation.supportFiltration_eval_boundedBy E hDiscFactor)
    rw [hRadiusEq] at h
    exact h
  · refine (hA.evaluationDegree E p hp hDiscFactor).trans (le_of_eq ?_)
    have e2 : (E.H : ℝ) = Hn := rfl
    have hSumEq : (∑ v, d.D (E.z v)) = ∑ v, d.D (nodeValue v) := rfl
    rw [hRadiusEq, e2, hSumEq]
    ring_nf
  obtain ⟨reductionDefect, hDefectNonneg, hReductionAux, hGoodReduction⟩ := hA.goodReduction E
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.degree2 * (∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) with hX
  have hXBound : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hLogLeThreeS : Real.log (2 * E.H * E.degree2) ≤ 3 * S := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.degree2) = Real.log 2 + Real.log E.H + Real.log E.degree2 := by
          have hHPos : (0 : ℝ) < E.H := hHnPos
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hHPos.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.degree2 ≤ E.degree2 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := hLogBound28
        linarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.degree2 := by
          have : 0 < E.degree2 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := hOneLeHn
        nlinarith
    have hSumLogLe : ∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.degree2 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hRadiusNonneg hRadiusLeS 2
      have h2 : (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 hLogLeThreeS hLogNonneg (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [hSumLe, h2, h3]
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
    (scaled_error_div_lambda_le_delta hS hδ hRadiusNonneg hRadiusLeS hXBound hΛ) ?_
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
  have hPairwiseMinorNotDvd : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 := by
    intro v v' hvw hdvd
    apply hvw
    apply hinj
    have hm : ((mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 : ℤ) : algClosureZMod P) = 0 :=
      (CharP.intCast_eq_zero_iff (algClosureZMod P) P _).2 hdvd
    push_cast at hm
    apply eq_of_common_linear_relation (hLiftNeZero v) (hnd v)
    have hw := hnd v'
    simp only [evalFirstRow] at hw
    rcases hLiftNeZero v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((mappedLift v 0 0 : ℤ) : algClosureZMod P) * hw - (LocalModels.point2 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (LocalModels.point2 (nd v')).1 * hm + ((mappedLift v 0 1 : ℤ) : algClosureZMod P) * hw
  obtain ⟨E', hReduced⟩ := E.exists_reduction_of_distinct_rows_mod P hPairwiseMinorNotDvd
  have hAdapted : E'.IsAdapted ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hPairNeZero (algClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have hg' : ∀ v, E'.g v = intMatrixCast (algClosureZMod P) (mappedLift v) := hReduced.1
      have := hEvalNeZero v
      simpa [LocalModels.Data2.ratio_scalar_descends, hg' v, intMatrixCast, evalFirstRow] using this
  have hDistFiberLt : dist (A.restrictValue P F) (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) < δ / 2 := by
    have h := (hGoodReduction P E' hReduced).2 p hAdapted
    have h0 := dist_nonneg (x := A.restrictValue P F) (y := E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)))
    nlinarith only [h, h0, hDefectLt, hDeltaPos]
  let z' : OnePoint (algClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.restrictValue P (nodeValue h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.restrictValue P (nodeValue v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have hFiberLimitEq : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    have hg' : ∀ v, E'.g v = intMatrixCast (algClosureZMod P) (mappedLift v) := hReduced.1
    rw [supportFiberLimit_eq_filtration (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, support_generic_fiber_smul E' _ hc0, support_generic_fiber_of_adapted E' hAdapted]
    · have := hnd v
      simpa [LocalModels.Data2.ratio_scalar_descends, hg' v, intMatrixCast, evalFirstRow] using this
    · rw [hReduced.2.1 v, hz' v]
      rfl
  have hSubUnitEqOne : mass2 ((A.res P).M.Sub Unit) = 1 := ForwardStep.mass_eq_one (A.res P)
  have hGH : dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.restrictValue P (nodeValue v)) (z (nd v)) := by
    calc dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hFiberLimitEq]; exact hDistFiberLt.le
          · exact dist_supportFiberLimit_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.restrictValue P (nodeValue v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have hFirstMomentEq : (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2 = ∑ v, (z (nd v)).mean2 := by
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
    _ ≤ δ / 2 + ∑ v, dist (A.restrictValue P (nodeValue v)) (z (nd v)) + |∑ v, (z (nd v)).mean2| := by
        rw [hFirstMomentEq] at *
        linarith
    _ ≤ ∑ v, dist (A.restrictValue P (nodeValue v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mean2| := by linarith

theorem dist_normalizeTrunc_bounded_le {x q : w.A.M.F} {A : ℕ} (hq : IsBoundedBy q (A : ℝ)) {e : ℝ}
    (h : dist x q ≤ e) : dist (LocalModels.normalizeTrunc A x) q ≤ e + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have h1 : dist (x.truncate2 (A : ℝ≥0)) (LocalModels.normalizeTrunc A x) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hq' : IsBoundedBy q ((A : ℝ≥0) : ℝ) := by simpa using hq
  have hc : q.truncate2 (A : ℝ≥0) = q := IsBoundedBy.truncate_eq_self hq'
  have h2 : dist (x.truncate2 (A : ℝ≥0)) q ≤ dist x q := by
    calc dist (x.truncate2 (A : ℝ≥0)) q = dist (x.truncate2 (A : ℝ≥0)) (q.truncate2 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x q := by simpa using (Filtration2.lipschitz_truncate (A : ℝ≥0)).dist_le_mul x q
  calc dist (LocalModels.normalizeTrunc A x) q ≤ dist (LocalModels.normalizeTrunc A x) (x.truncate2 (A : ℝ≥0)) + dist (x.truncate2 (A : ℝ≥0)) q :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (LocalModels.normalizeTrunc A x)]; linarith

end ZetaTheory.ReducedFibreApproximation
