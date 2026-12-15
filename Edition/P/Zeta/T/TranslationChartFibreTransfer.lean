/- Reading edition
Establishes rationality and reduction estimates for generic fibres of integer translation
charts and transfers Gram lower bounds through prime field interpolation.
-/

module

public import P.ZeroEstimates.P.ProjectivePointSeparationBounds
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.Zeta.P.PrimeReductionGramLift
public import P.PrimeCoordinates.R.RoundedFiltrationInterpolation

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.isPadicScaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.EvaluationPoints

def shiftComplexityBound (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (T : ℝ) : ℝ :=
  2 * D.degree2 * (∑ v, w.d.D (D.z v) + 2000 * (D.degree2 : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.degree2)))

def translationFibreHeightBound (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (T : ℝ) : ℝ :=
  ∑ v, w.d.D (D.z v) + (D.degree2 : ℝ) ^ 2 * T ^ 2 + 2000 * (D.degree2 : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.degree2))

private theorem int_cast_ne_in_alg_closure (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : algClosureZMod P) ≠ (b : algClosureZMod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (algClosureZMod P)).injective
  simpa [map_intCast] using hab

private theorem int_lift_points_injective (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (intLiftPoints P cs) := by
  intro a b hab
  by_contra hNonzero
  exact int_cast_ne_in_alg_closure P (fun h => hNonzero (hinj h)) (OnePoint.coe_injective hab)

private theorem log_two_mul_height_mul_radius_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have hHPos : (0 : ℝ) < H := by exact_mod_cast hH
  have hRPos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul hHPos.ne' (by positivity)]
  linarith

private theorem radius_sq_mul_log_height_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_two_mul_height_mul_radius_le hH hLogHLeTSq hpos) (by positivity)

private theorem exists_integral_support_data_of_shifts (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticModel.IntegralSupportData w.A m, E.toData2 = D ∧ (∀ v, E.mappedLift v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let mappedLift : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let coeffBound : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨ArithmeticModel.IntegralSupportData.mk D mappedLift ?_ ?_ hfin coeffBound ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [mappedLift, shear6, intMatrixCast]
  · intro v
    simp [mappedLift, Matrix.det_fin_two]
  · intro v
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have hWitness : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [mappedLift] <;> omega
  · simp [coeffBound]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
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

private theorem is_adapted_of_ne_shifts {A : ArithmeticModel} {m : ℕ} (D : LocalModels.Data2 A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.IsAdapted ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [LocalModels.Data2.ratio_scalar_descends, hg v, shear6] at h'
  simp at h'
  linear_combination h'

open Classical in
theorem translation_fibre_reduction_dist_sq_le (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.ForMostGoodPrimes (shiftComplexityBound w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v)) →
        dist (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)))
          (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ^ 2 ≤
            4 * D.degree2 * K := by
  classical
  obtain ⟨E, hE, hLiftEq20, hOneLeH, hLogHLeTSq⟩ := exists_integral_support_data_of_shifts w D cs hg hfin hLogBound28
  subst hE
  obtain ⟨reductionDefect, hDefectSpec, hsum, hReductionBound⟩ := w.additionLawsExistIff.goodReduction E
  have hbound : ∑ P ∈ ω.S, reductionDefect P * Real.log P ≤ shiftComplexityBound w E.toData2 T := by
    refine (hsum ω.S).trans ?_
    unfold shiftComplexityBound
    have h2 := radius_sq_mul_log_height_le (R := E.degree2) hOneLeH hLogHLeTSq
    have h3 : 0 ≤ 2 * (E.degree2 : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := PrimeWeights2.forMost_lt_of_weighted_log_sum ω reductionDefect hDefectSpec hK hbound
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := int_lift_points_injective P hinj
  have hEvalZero : ∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (intLiftPoints P cs v)) = 0 := by
    intro v
    simp [evalFirstRow, hLiftEq20 v, LocalModels.point2, intLiftPoints]
  have hSNe : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  obtain ⟨E', hAdapted2⟩ := E.exists_reduction_of_distinct_rows_mod P (pairwise_not_dvd_det E P (intLiftPoints P cs) hnd hEvalZero)
  have h1 : supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      E'.supportFiltration.eval2 (LocalModels.point2 ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) := by
    refine supportFiberLimit_eq_filtration (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z _ E' (intLiftPoints P cs) ?_ ?_ ?_
    · intro v; simp
    · intro v
      have := hEvalZero v
      simp only [evalFirstRow] at this
      simp only [LocalModels.Data2.ratio_scalar_descends, hAdapted2.1 v, intMatrixCast, Matrix.map_apply]
      exact this
    · intro v; rw [hAdapted2.2.1 v, hz v]
  have hAdaptedS : E'.IsAdapted (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    intro h'
    apply int_cast_ne_in_alg_closure P (fun h => hsne v h.symm)
    simp only [LocalModels.Data2.ratio_scalar_descends, hAdapted2.1 v, intMatrixCast, Matrix.map_apply, hLiftEq20 v] at h'
    simp at h'
    linear_combination h'
  have hd := (hReductionBound P E' hAdapted2).2 (s, 1) hAdaptedS
  have hq : intPairToRat (s, 1) = ((s : ℚ), 1) := by simp [intPairToRat]
  rw [hq, ← LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 (is_adapted_of_ne_shifts E.toData2 cs hg s hSNe)] at hd
  have hPointToModel : LocalModels.point2 ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((s : algClosureZMod P), 1) := by simp [LocalModels.point2]
  have hAdaptedPoint : E'.IsAdapted ((s : algClosureZMod P), 1) := by simpa using hAdaptedS
  rw [h1, hPointToModel, LocalModels.Data2.supportFiltration_eval_of_adapted E' hAdaptedPoint]
  have hd' : dist (w.A.restrictValue P (E.toData2.supportFiltration.eval2 ((s : ℚ), 1))) (E'.eval2 ((s : algClosureZMod P), 1)) ^ 2 ≤
      4 * E.degree2 * reductionDefect P := by simpa using hd
  refine hd'.trans ?_
  have := hDefectSpec P
  have hFourNonneg : (0 : ℝ) ≤ 4 * E.degree2 := by positivity
  nlinarith [hPK.le]

theorem translation_generic_fibre_is_rat (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (hFirstMomentSum2 : ∑ v, (D.z v).mean2 = 0) :
    IsRat w.d (D.supportFiltration.eval2 ((s : ℚ), 1)) D.degree2 (translationFibreHeightBound w D T) := by
  obtain ⟨E, hE, hLiftEq20, hOneLeH, hLogHLeTSq⟩ := exists_integral_support_data_of_shifts w D cs hg hfin hLogBound28
  subst hE
  have hoff := is_adapted_of_ne_shifts E.toData2 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin hp0, ?_, ?_, ?_⟩
  · rw [LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hp0]; exact hFirstMomentSum2
  · exact AuxiliaryTheory.PrimeCoordinates.EventMeasure.bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hp0)
  · have hfh := w.additionLawsExistIff.evaluationDegree E (s, 1) isCoprime_one_right (by simpa [intPairToRat] using hoff)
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
    have h2 := radius_sq_mul_log_height_le (R := E.degree2) hOneLeH hLogHLeTSq
    have h5 : (E.degree2 : ℝ) ^ 2 * ht (s, 1) ≤ (E.degree2 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left hHeightLe (by positivity)
    unfold translationFibreHeightBound
    nlinarith [h2, h5]

theorem gram_fibre_interp_eq_lifted_gram (w : ZeroEstimates.Setup2) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) (Y : (w.core P).W'.M.F) :
    pairing2 (fibreInterp (P : ℕ) C Z r) Y = pairing2 (supportFiberLimit (P : ℕ) (C.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)))
      (fun t => (w.core P).shiftIncrement (Z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) t)))
        (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) r)) ((w.core P).shiftIncrement Y) := by
  rw [← ((w.core P).gram_norm_pushforward (fibreInterp (P : ℕ) C Z r) Y).1]
  unfold fibreInterp Core.shiftIncrement
  rw [supportFiberLimit_map]

open Classical in
theorem translation_generic_fibre_gram_lower (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (hFirstMomentSum2 : ∑ v, (D.z v).mean2 = 0)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.PathApproximation y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.degree2 : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v)) →
        b ≤ pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) (w.A.restrictValue P y))
    (hε : ε + shiftComplexityBound w D T / (K * ω.Λ) + (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.degree2 * K) * norm2 y - ((norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) + norm2 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
  classical
  have hBound := translation_generic_fibre_is_rat w D cs hg hfin hLogBound28 s hs hLogLeTSq hFirstMomentSum2
  have hx : w.PathApproximation (D.supportFiltration.eval2 ((s : ℚ), 1)) D.degree2 (translationFibreHeightBound w D T) 0 := ⟨_, hBound, by simp⟩
  have hLower := translation_fibre_reduction_dist_sq_le w ω D cs hg hfin hLogBound28 s hK
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 ω h hLower
  have hb : ω.ForMostGoodPrimes (ε + shiftComplexityBound w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.degree2 * K) * norm2 y ≤ pairing2 (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1))) (w.A.restrictValue P y) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hDistinct⟩, hnr⟩
    have hnd := int_lift_points_injective P hinj
    let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      Function.extend (intLiftPoints P cs) (fun v => w.A.restrictValue P (D.z v)) 0
    have hz : ∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := hDistinct z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := abs_inner_sub_le_norm_mul_dist (w.A.restrictValue P y) (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)))
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
    rw [ArithmeticModel.norm_reduce, inner_comm (w.A.restrictValue P y), inner_comm (w.A.restrictValue P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (normOf_nonneg y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (DegreeTheory.D_nonneg w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ translationFibreHeightBound w D T := (DegreeTheory.D_nonneg w.d hBound.fin).trans hBound.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.degree2; linarith
  have hKLamPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
  have hRatioNonneg : 0 ≤ (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ hKLamPos.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have hSumLtOne : ε + shiftComplexityBound w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift.gram_lower_of_forMostGoodPrimes w hx hy hδ hS hS' hK ω hb hSumLtOne hε
  rw [zero_add] at hD
  linarith [hD]

end ZetaTheory.IsAdmissibleZeta.isPadicScaling
