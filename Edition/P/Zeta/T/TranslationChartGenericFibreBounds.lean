/- Reading edition
Combines integral lifts of translation charts, generic fibre bounds, and path
approximation estimates to obtain a lower bound for the generic fibre Gram pairing.
-/

module

public import P.Zeta.T.TranslationChartFibreTransfer
public import P.Zeta.P.PrimeReductionGramLift
public import P.PrimeCoordinates.R.RoundedFiltrationInterpolation
public import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.InterpolationGramBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.EvaluationPoints ZetaTheory.IsAdmissibleZeta.isPadicScaling

private theorem exists_integral_support_data_of_shifts2 (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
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

private theorem adapted_of_ne_nodes {A : ArithmeticModel} {m : ℕ} (D : LocalModels.Data2 A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.IsAdapted ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [LocalModels.Data2.ratio_scalar_descends, hg v, shear6] at h'
  simp at h'
  linear_combination h'

private theorem log_two_mul_height_mul_radius_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have hHPos : (0 : ℝ) < H := by exact_mod_cast hH
  have hRPos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul hHPos.ne' (by positivity)]
  linarith

private theorem sq_mul_log_two_mul_height_mul_radius_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogHLeTSq : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_two_mul_height_mul_radius_le hH hLogHLeTSq hpos) (by positivity)

private theorem translation_generic_fibre_bounds (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    w.A.isFiniteBasic (D.supportFiltration.eval2 ((s : ℚ), 1)) ∧ IsBoundedBy (D.supportFiltration.eval2 ((s : ℚ), 1)) D.degree2 ∧
      w.d.D (D.supportFiltration.eval2 ((s : ℚ), 1)) ≤ translationFibreHeightBound w D T := by
  obtain ⟨E, hE, hIntegralDataSpec, hIntegralDataBound, hLogHLeTSq⟩ := exists_integral_support_data_of_shifts2 w D cs hg hfin hLogBound28
  subst hE
  have hoff := adapted_of_ne_nodes E.toData2 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin hp0, ?_, ?_⟩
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
    have h2 := sq_mul_log_two_mul_height_mul_radius_le (R := E.degree2) hIntegralDataBound hLogHLeTSq
    have h5 : (E.degree2 : ℝ) ^ 2 * ht (s, 1) ≤ (E.degree2 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left hHeightLe (by positivity)
    unfold translationFibreHeightBound
    nlinarith [h2, h5]

private theorem injective_closure_points_of_mod (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (intLiftPoints P cs) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro a b hab
  by_contra hNonzero
  have h : ((cs a : ℤ) : ZMod P) ≠ ((cs b : ℤ) : ZMod P) := fun h => hNonzero (hinj h)
  apply h
  apply (algebraMap (ZMod P) (algClosureZMod P)).injective
  simpa [map_intCast, intLiftPoints] using OnePoint.coe_injective hab

open Classical in
theorem generic_fibre_gram_lower_of_path (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = shear6 (cs v)) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (hLogLeTSq : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} (hMeanZero11 : y.mean2 = 0) {R B e : ℝ} (hy : w.PathApproximation y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.degree2 : ℝ) + |(D.supportFiltration.eval2 ((s : ℚ), 1)).mean2| + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v)) →
        b ≤ pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) (w.A.restrictValue P y))
    (hε : ε + shiftComplexityBound w D T / (K * ω.Λ) + (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.degree2 * K) * norm2 y - ((norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) + norm2 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
  classical
  obtain ⟨point, hxR, hWitnessSpec4⟩ := translation_generic_fibre_bounds w D cs hg hfin hLogBound28 s hs hLogLeTSq
  have hxc := IsRat.center2 w.additionLawsExistIff point hxR
  have hx : w.PathApproximation (D.supportFiltration.eval2 ((s : ℚ), 1)).center2 (D.degree2 + |(D.supportFiltration.eval2 ((s : ℚ), 1)).mean2|) (translationFibreHeightBound w D T) 0 :=
    ⟨_, ⟨hxc.fin, hxc.mean, hxc.range, hxc.ht.trans hWitnessSpec4⟩, by simp⟩
  have hGramEqOfFirstMomentZero : ∀ (L : Type) [CompleteValuedLattice L] (u v : Filtration2 L), v.mean2 = 0 → pairing2 u.center2 v = pairing2 u v := by
    intro L _ u v hWitness
    unfold Filtration2.center2
    rw [Filtration2.inner_translate_left, hWitness, mul_zero, add_zero]
  have hLower := translation_fibre_reduction_dist_sq_le w ω D cs hg hfin hLogBound28 s hK
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 ω h hLower
  have hb : ω.ForMostGoodPrimes (ε + shiftComplexityBound w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.degree2 * K) * norm2 y ≤ pairing2 (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)).center2) (w.A.restrictValue P y) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hPointSpec⟩, hnr⟩
    have hnd := injective_closure_points_of_mod P hinj
    let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      Function.extend (intLiftPoints P cs) (fun v => w.A.restrictValue P (D.z v)) 0
    have hz : ∀ v, z (intLiftPoints P cs v) = w.A.restrictValue P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := hPointSpec z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := abs_inner_sub_le_norm_mul_dist (w.A.restrictValue P y) (w.A.restrictValue P (D.supportFiltration.eval2 ((s : ℚ), 1)))
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P cs)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
    rw [ArithmeticModel.norm_reduce, inner_comm (w.A.restrictValue P y), inner_comm (w.A.restrictValue P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (normOf_nonneg y)
    have h5 := (abs_le.mp h3).1
    have hReducedFirstMomentZero : (w.A.restrictValue P y).mean2 = 0 := by rw [(degree_reduce P y).1, hMeanZero11]
    rw [Lift.reduce_centered, hGramEqOfFirstMomentZero _ _ _ hReducedFirstMomentZero]
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (DegreeTheory.D_nonneg w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ translationFibreHeightBound w D T := (DegreeTheory.D_nonneg w.d point).trans hWitnessSpec4
  have hS0 : 0 ≤ S := by
    have := Nat.cast_nonneg (α := ℝ) D.degree2
    have := abs_nonneg (D.supportFiltration.eval2 ((s : ℚ), 1)).mean2
    linarith
  have hKLamPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
  have hRatioNonneg : 0 ≤ (translationFibreHeightBound w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ hKLamPos.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have hSumLtOne : ε + shiftComplexityBound w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift.gram_lower_of_forMostGoodPrimes w hx hy hδ hS hS' hK ω hb hSumLtOne hε
  rw [zero_add, hGramEqOfFirstMomentZero _ _ _ hMeanZero11] at hD
  have hn := Filtration2.norm_truncation_le (mass_sub_eq_one w.A) (D.supportFiltration.eval2 ((s : ℚ), 1))
  have hErrorBoundNonneg : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by
    have he : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
    have := Real.sqrt_nonneg (8 * S * K)
    linarith
  have hm := mul_le_mul_of_nonneg_right (add_le_add_right hn (norm2 y)) hErrorBoundNonneg
  linarith [hD, hm]

end ZetaTheory.InterpolationGramBounds
