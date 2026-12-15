/- Reading edition
Constructs integral support data for graded filtration data with an infinity chart, shows
rationality and prime-reduction closeness of the generic fiber to a support fiber limit,
and lifts prime Gram bounds to the generic fiber.
-/

module

public import P.Zeta.T.TranslationChartFibreTransfer
public import P.PrimeCoordinates.R.RoundedFiltrationInterpolation

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GenericFiberGramLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.EvaluationPoints ZetaTheory.IsAdmissibleZeta.isPadicScaling

private def inftyChartIntMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem intMatrixCast_inftyChart : intMatrixCast ℚ inftyChartIntMatrix = LocalModels.chartMatrix (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [inftyChartIntMatrix, intMatrixCast, LocalModels.chartMatrix]

private theorem intCast_ne_algClosureZMod (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : algClosureZMod P) ≠ (b : algClosureZMod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (algClosureZMod P)).injective
  simpa [map_intCast] using hab

private def shiftPointsWithInfinity (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (algClosureZMod P) :=
  Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (intLiftPoints P cs) OnePoint.infty

private theorem injective_intLiftPointsWithInfty (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (shiftPointsWithInfinity P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [shiftPointsWithInfinity, intLiftPoints] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [shiftPointsWithInfinity, intLiftPoints] at hab
    | cast b =>
      simp only [shiftPointsWithInfinity, Fin.snoc_castSucc, intLiftPoints] at hab
      by_contra hNonzero
      exact intCast_ne_algClosureZMod P (fun h => hNonzero (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem mem_insert_infty_iff_mem_range (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (algClosureZMod P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs)) ↔ t ∈ Set.range (shiftPointsWithInfinity P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [shiftPointsWithInfinity]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [shiftPointsWithInfinity]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [shiftPointsWithInfinity]
    | cast u => simp [shiftPointsWithInfinity]

private theorem log_two_mul_le_sq_add_log {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have hHPos : (0 : ℝ) < H := by exact_mod_cast hH
  have hRPos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul hHPos.ne' (by positivity)]
  linarith

private theorem sq_mul_log_two_mul_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_two_mul_le_sq_add_log hH hLogHLeTSq hpos) (by positivity)

private theorem exists_integralSupportData_with_infty (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = shear6 (cs v)) (hgl : D.g (Fin.last m) = LocalModels.chartMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ} (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticModel.IntegralSupportData w.A (m + 1), E.toData2 = D ∧ (∀ v : Fin m, E.mappedLift v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.mappedLift (Fin.last m) = inftyChartIntMatrix ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let coeffBound : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ coeffBound := by
    intro v
    have hWitness : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [coeffBound]
    omega
  have hLeBound : matrixHeight inftyChartIntMatrix ≤ coeffBound := by
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [inftyChartIntMatrix, coeffBound]
  let mappedLift : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) inftyChartIntMatrix
  refine ⟨ArithmeticModel.IntegralSupportData.mk D mappedLift ?_ ?_ hfin coeffBound ?_, rfl, fun v => by simp [mappedLift], by simp [mappedLift], by simp [coeffBound], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [mappedLift, hgl, intMatrixCast_inftyChart]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [mappedLift, shear6, intMatrixCast]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [mappedLift, inftyChartIntMatrix, Matrix.det_fin_two]
    | cast v => simp [mappedLift, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [mappedLift] using hLeBound
    | cast v =>
      unfold matrixHeight
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [mappedLift] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
  rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | hNonzero
  · rw [h0, Finset.sup_empty]
    simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
    positivity
  · obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup _ hNonzero (fun v => (cs v).natAbs)
    rw [hWitness]
    have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [h1]
    exact hLogBound28 v

private theorem isAdapted_of_ne_centers {A : ArithmeticModel} {m : ℕ} (D : LocalModels.Data2 A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = shear6 (cs v)) (hgl : D.g (Fin.last m) = LocalModels.chartMatrix OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.IsAdapted ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [LocalModels.Data2.ratio_scalar_descends, hgl, LocalModels.chartMatrix]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [LocalModels.Data2.ratio_scalar_descends, hg v, shear6] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem forMostGoodPrimes_genericFiber_close (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {m : ℕ} (D : LocalModels.Data2 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = shear6 (cs v)) (hgl : D.g (Fin.last m) = LocalModels.chartMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.ForMostGoodPrimes (shiftComplexityBound w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.restrictValue P (D.z (Fin.last m)) →
        dist (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)))
          (supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs))) z
            ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ^ 2 ≤ 4 * D.degree2 * K := by
  classical
  obtain ⟨E, hE, hESpec, hHeightSpec, hOneLeH, hLogHLeTSq⟩ := exists_integralSupportData_with_infty w D cs hg hgl hfin hLogBound28
  subst hE
  obtain ⟨reductionDefect, hDefectSpec, hsum, hTransformEq6⟩ := w.additionLawsExistIff.goodReduction E
  have hbound : ∑ P ∈ ω.S, reductionDefect P * Real.log P ≤ shiftComplexityBound w E.toData2 T := by
    refine (hsum ω.S).trans ?_
    unfold shiftComplexityBound
    have h2 := sq_mul_log_two_mul_le (R := E.degree2) hOneLeH hLogHLeTSq
    have h3 : 0 ≤ 2 * (E.degree2 : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := PrimeWeights2.forMost_lt_of_weighted_log_sum ω reductionDefect hDefectSpec hK hbound
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := injective_intLiftPointsWithInfty P hinj
  have hEvalZero : ∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (shiftPointsWithInfinity P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [evalFirstRow, hHeightSpec, inftyChartIntMatrix, LocalModels.point2, shiftPointsWithInfinity]
    | cast v => simp [evalFirstRow, hESpec v, LocalModels.point2, shiftPointsWithInfinity, intLiftPoints]
  obtain ⟨E', hESpec2⟩ := E.exists_reduction_of_distinct_rows_mod P (pairwise_not_dvd_det E P (shiftPointsWithInfinity P cs) hnd hEvalZero)
  have h1 : supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs))) z
      ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) = E'.supportFiltration.eval2 (LocalModels.point2 ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) := by
    refine supportFiberLimit_eq_filtration (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs))) z _ E' (shiftPointsWithInfinity P cs)
      (mem_insert_infty_iff_mem_range P cs) ?_ ?_
    · intro v
      have := hEvalZero v
      simp only [evalFirstRow] at this
      simp only [LocalModels.Data2.ratio_scalar_descends, hESpec2.1 v, intMatrixCast, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [hESpec2.2.1 (Fin.last m)]; simpa [shiftPointsWithInfinity] using hzi.symm
      | cast v => rw [hESpec2.2.1 v.castSucc]; simpa [shiftPointsWithInfinity] using (hz v).symm
  have hSNe : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have hAdaptedS : E'.IsAdapted (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [LocalModels.Data2.ratio_scalar_descends, hESpec2.1, intMatrixCast, Matrix.map_apply, hHeightSpec, inftyChartIntMatrix]
    | cast v =>
      intro h'
      apply intCast_ne_algClosureZMod P (fun h => hsne v h.symm)
      simp only [LocalModels.Data2.ratio_scalar_descends, hESpec2.1 v.castSucc, intMatrixCast, Matrix.map_apply, hESpec v] at h'
      simp at h'
      linear_combination h'
  have hd := (hTransformEq6 P E' hESpec2).2 (s, 1) hAdaptedS
  have hq : intPairToRat (s, 1) = ((s : ℚ), 1) := by simp [intPairToRat]
  rw [hq, ← LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 (isAdapted_of_ne_centers E.toData2 cs hg hgl s hSNe)] at hd
  have hPointToModel : LocalModels.point2 ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((s : algClosureZMod P), 1) := by simp [LocalModels.point2]
  have hAdaptedPoint : E'.IsAdapted ((s : algClosureZMod P), 1) := by simpa using hAdaptedS
  rw [h1, hPointToModel, LocalModels.Data2.supportFiltration_eval_of_adapted E' hAdaptedPoint]
  have hd' : dist (w.A.restrictValue P (E.toData2.supportFiltration.eval2 ((s : ℚ), 1))) (E'.eval2 ((s : algClosureZMod P), 1)) ^ 2 ≤
      4 * E.degree2 * reductionDefect P := by simpa using hd
  refine hd'.trans ?_
  have := hDefectSpec P
  have hFourNonneg : (0 : ℝ) ≤ 4 * E.degree2 := by positivity
  nlinarith [hPK.le]

theorem isRat_translate_genericFiber (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = shear6 (cs v)) (hgl : D.g (Fin.last m) = LocalModels.chartMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 (-∑ v, (D.z v).mean2)) (2 * (D.degree2 : ℝ)) (translationFibreHeightBound w D T) := by
  obtain ⟨E, hE, -, -, hOneLeH, hLogHLeTSq⟩ := exists_integralSupportData_with_infty w D cs hg hgl hfin hLogBound28
  subst hE
  have hoff := isAdapted_of_ne_centers E.toData2 cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.toData2.supportFiltration.eval2 ((s : ℚ), 1)).mean2 = ∑ v, (E.toData2.z v).mean2 := LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hp0
  have hEProp := LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hp0
  have hMassEqOne : AuxiliaryTheory.mass2 (w.A.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.A.mass
  refine ⟨(ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin hp0).translate2 _, ?_, ?_, ?_⟩
  · rw [AuxiliaryTheory.Filtration2.degree_translate, hMassEqOne, hm]; ring
  · have hr := (AuxiliaryTheory.PrimeCoordinates.EventMeasure.bounded_of_integerStep2 hEProp).translate2 (-∑ v, (E.toData2.z v).mean2)
    have hab : |-∑ v, (E.toData2.z v).mean2| ≤ (E.toData2.degree2 : ℝ) := by
      rw [abs_neg, ← hm]; exact ((AuxiliaryTheory.PrimeCoordinates.EventMeasure.bounded_of_integerStep2 hEProp).norm_le_of_boundedBy hMassEqOne).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.D_smul_translate 1 (-∑ v, (E.toData2.z v).mean2) (E.toData2.supportFiltration.eval2 ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.additionLawsExistIff.evaluationDegree E (s, 1) isCoprime_one_right (by simpa [intPairToRat] using hoff)
    have hq : intPairToRat (s, 1) = ((s : ℚ), 1) := by simp [intPairToRat]
    rw [hq] at hfh
    rw [LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hoff]
    have hHeightLe : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ hLogLeTSq
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := sq_mul_log_two_mul_le (R := E.degree2) hOneLeH hLogHLeTSq
    have h5 : (E.degree2 : ℝ) ^ 2 * ht (s, 1) ≤ (E.degree2 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left hHeightLe (by positivity)
    unfold translationFibreHeightBound
    nlinarith [h2, h5]


open Classical in
theorem gram_genericFiber_lower_bound (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {m : ℕ} (D : LocalModels.Data2 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = shear6 (cs v)) (hgl : D.g (Fin.last m) = LocalModels.chartMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.PathApproximation y R B e) (hy0 : y.mean2 = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.degree2 : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.restrictValue P (D.z (Fin.last m)) →
        b ≤ pairing2 (supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs))) z
          ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) (w.A.restrictValue P y))
    (hε : ε + shiftComplexityBound w D T / (K * ω.Λ) + (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.degree2 * K) * norm2 y - ((norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) + norm2 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).mean2 with hc
  have hForS := isRat_translate_genericFiber w D cs hg hgl hfin hT hLogBound28 s hs hLogLeTSq
  have hx : w.PathApproximation ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c) (2 * (D.degree2 : ℝ)) (translationFibreHeightBound w D T) 0 :=
    ⟨_, hForS, (dist_self _).le⟩
  have hGoodPrimes := forMostGoodPrimes_genericFiber_close w ω D cs hg hgl hfin hT hLogBound28 s hK
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 ω h hGoodPrimes
  have hb : ω.ForMostGoodPrimes (ε + shiftComplexityBound w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.degree2 * K) * norm2 y ≤ pairing2 (w.A.restrictValue P ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c)) (w.A.restrictValue P y) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hCond⟩, hnr⟩
    have hTransformEq6 : w.A.restrictValue P ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c) =
        (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1))).translate2 c :=
      Filtration2.ext (funext fun a => by simp [ArithmeticModel.restrictValue])
    rw [hTransformEq6, AuxiliaryTheory.Filtration2.inner_translate_left, (degree_reduce P y).1, hy0, mul_zero, add_zero]
    have hnd := injective_intLiftPointsWithInfty P hinj
    let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      Function.extend (shiftPointsWithInfinity P cs) (fun v => w.A.restrictValue P (D.z v)) 0
    have hzI : ∀ v, z (shiftPointsWithInfinity P cs v) = w.A.restrictValue P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v.castSucc) := by
      intro v; simpa [shiftPointsWithInfinity] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.restrictValue P (D.z (Fin.last m)) := by
      simpa [shiftPointsWithInfinity] using hzI (Fin.last m)
    have h1 := hCond z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := abs_inner_sub_le_norm_mul_dist (w.A.restrictValue P y) (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)))
      (supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P cs))) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
    rw [ArithmeticModel.norm_reduce, inner_comm (w.A.restrictValue P y), inner_comm (w.A.restrictValue P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (normOf_nonneg y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (DegreeTheory.D_nonneg w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ translationFibreHeightBound w D T := (DegreeTheory.D_nonneg w.d hForS.fin).trans hForS.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.degree2; linarith
  have hKLamPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
  have hRatioNonneg : 0 ≤ (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ hKLamPos.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have hSumLtOne : ε + shiftComplexityBound w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift.gram_lower_of_forMostGoodPrimes w hx hy hδ hS hS' hK ω hb hSumLtOne hε
  rw [zero_add, AuxiliaryTheory.Filtration2.inner_translate_left, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : norm2 ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c) ^ 2 ≤ norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ^ 2 := by
    rw [← inner_self, ← inner_self, AuxiliaryTheory.Filtration2.inner_translate_left, hForS.mean, mul_zero, add_zero,
      AuxiliaryTheory.Filtration2.inner_translate_right, LocalModels.Data2.supportFiltration_degree_eq_sum D hp0]
    nlinarith [sq_nonneg c]
  have hnx : norm2 ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c) ≤ norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) := by
    nlinarith [normOf_nonneg ((D.supportFiltration.eval2 ((s : ℚ), 1)).translate2 c), normOf_nonneg (D.supportFiltration.eval2 ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have hSumNonneg : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx hSumNonneg]

end ZetaTheory.IsAdmissibleZeta.GenericFiberGramLift
