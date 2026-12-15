/- Reading edition
Under degree estimates, bounds the distance from the reduced centered fiber of a
matrix-lifted family to the fiber limit by summed component distances, δ, and the total
first moment.
-/

module
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.UniformProfileFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

open Classical in
theorem lifted_fiber_limit_dist_le (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ)
    {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hOneLeHn3 : 1 ≤ Hn) (hLogBound28 : Real.log Hn ≤ S) {R : ℕ} (y : Fin k → A.M.F) (hy : ∀ v, LocalModels.IsIntegerStep (y v) R)
    (hfin : ∀ v, A.isFiniteBasic (y v)) (hρ : (k : ℝ) * R ≤ S) (hB : ∑ v, d.D (y v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ω.ForMostGoodPrimes δ fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
      (LocalModels.point2 s).1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s).2 * (p.1 : algClosureZMod P) → ∀ z : OnePoint (algClosureZMod P) → (A.res P).M.F,
        dist (A.restrictValue P ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).eval2 (intPairToRat p)).center2)
            (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mean2| := by
  classical
  have hPairNeZero : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    obtain ⟨u₀, u₁, huv⟩ := id hp
    intro K _
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := integerExpansionData mappedLift hDetOne5 hap y R hy hfin Hn hH with hE
  have hRadiusEq : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq mappedLift hDetOne5 hap y R hy
  have hHEq : E.H = Hn := rfl
  have hMappedLiftEq : E.mappedLift = mappedLift := rfl
  have hZEq : ∀ v, E.z v = y v := fun _ => rfl
  have hSumDLeS : ∑ v, d.D (E.z v) ≤ S := hB
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hRadiusLeS : (E.degree2 : ℝ) ≤ S := by rw [hRadiusEq]; exact hρ
  have hHnPos : (0 : ℝ) < Hn := by exact_mod_cast hOneLeHn3
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn3
  obtain ⟨reductionDefect, hDefectNonneg, hReductionAux, hGoodReduction⟩ := hA.goodReduction E
  have hSPos : (0 : ℝ) < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.degree2 * (∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) with hX
  have hXLe : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have hLogBound28 : Real.log (2 * E.H * E.degree2) ≤ 3 * S := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.degree2) = Real.log 2 + Real.log E.H + Real.log E.degree2 := by
          have hHPos : (0 : ℝ) < E.H := by rw [hHEq]; exact hHnPos
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hHPos.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.degree2 ≤ E.degree2 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [hHEq]; exact hLogBound28
        linarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := by
      rcases eq_or_lt_of_le hRadiusNonneg with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.degree2 := by
          have : 0 < E.degree2 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [hHEq]; exact hOneLeHn
        nlinarith
    have hSumLogLe : ∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.degree2 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hRadiusNonneg hRadiusLeS 2
      have h2 : (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 hLogBound28 hLogNonneg (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [hSumDLeS, h2, h3]
    have hRhsNonneg : 0 ≤ S + 6000 * S ^ 3 := by positivity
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
  set F := E.eval2 (intPairToRat p) with hF
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω f hfNonneg (K := 1) one_pos hSumFLogLe)
    (scaled_error_div_lambda_le_delta hS hδ hRadiusNonneg hRadiusLeS hXLe hΛ) ?_
  intro P _ hfP nd hinj hnd s hs hCond z
  show dist (A.restrictValue P F.center2) _ ≤ _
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
  obtain ⟨c, hc0, hcs⟩ := exists_smul_of_cross_mul_eq (hPairNeZero (algClosureZMod P)) hCond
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
  obtain ⟨E', hReduced⟩ := E.exists_reduction_of_distinct_rows_mod P hDetNotDvd
  have hAdapted : E'.IsAdapted ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hPairNeZero (algClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := hEvalNeZero v
      simpa [LocalModels.Data2.ratio_scalar_descends, hReduced.1 v, hMappedLiftEq, intMatrixCast, evalFirstRow] using this
  have hDistFiberLt : dist (A.restrictValue P F) (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) < δ / 2 := by
    have h := (hGoodReduction P E' hReduced).2 p hAdapted
    have h0 := dist_nonneg (x := A.restrictValue P F) (y := E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)))
    nlinarith only [h, h0, hDefectLt, hDeltaPos]
  let z' : OnePoint (algClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.restrictValue P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.restrictValue P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dite_eq_left_iff, dif_pos h]
    rw [hinj h.choose_spec]
  have hFiberLimitEq : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
    rw [supportFiberLimit_eq_filtration (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, support_generic_fiber_smul E' _ hc0, support_generic_fiber_of_adapted E' hAdapted]
    · have := hnd v
      simpa [LocalModels.Data2.ratio_scalar_descends, hReduced.1 v, hMappedLiftEq, intMatrixCast, evalFirstRow] using this
    · rw [hReduced.2.1 v, hz' v, hZEq v]
  have hSubUnitEqOne : mass2 ((A.res P).M.Sub Unit) = 1 := ForwardStep.mass_eq_one (A.res P)
  have hGH : dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) := by
    calc dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.restrictValue P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hFiberLimitEq]; exact hDistFiberLt.le
          · exact dist_supportFiberLimit_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) := by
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
    _ ≤ δ / 2 + ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + |∑ v, (z (nd v)).mean2| := by
        rw [hFirstMomentEq] at *
        linarith
    _ ≤ ∑ v, dist (A.restrictValue P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mean2| := by linarith

end ZetaTheory.WeightedStepFiberCompatibility.UniformProfileFilter
