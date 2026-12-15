/- Reading edition
Uses bounds for integral rescaling and common integer multiples of algebraic numbers to
construct an indexed family of algebraic integers.
-/

import P.Periods.R.ResultantHouseBounds

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

open ResultantHouseBounds in
theorem integral_array_of_height_bounds : DenominatorClearingStatement → integralSpecializationStatement := by
  intro hC L _ ι _ G δ t H v ht hH hBound
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((hBound i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((hBound i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (integersToAlgebraic L)) :=
    MvPolynomial.map_injective _ integers_to_algebraic_injective
  have hrel : ∀ i, relationPolynomial2 (v i) = (tripleForm (w i)).map (MvPolynomial.map (integersToAlgebraic L)) := by
    intro i
    rw [relationPolynomial_map, relation_poly_eq_triple_form]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => tripleForm (w i)
  have hDegPos : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (hBound i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have hDegLe : ∀ i, (P i).natDegree ≤ δ := fun i => nat_degree_triple_form_linear_le _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (hDegPos i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have hLeadNeZero : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    resultant_derivative_ne_zero3 _ (by rw [← hrel i]; exact (hBound i).1)
  have hNormDeg : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have hDerivDegreeBound : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [hNormDeg]; have := hDegLe i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with hQDef
  have hQNeZero : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hLeadNeZero i) (hr0 i)
  have hCoeffDeg : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    integral_normalization_total_degree_le _ (fun k => coeff_triple_form_total_degree_le _ k) (hDegLe i) k
  have hQDeg : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact coeff_triple_form_total_degree_le _ _
          · refine (resultant_total_degree_le _ _ _ _ (δ + δ * δ) (hCoeffDeg i)
              (derivative_coeff_total_degree_le _ _ (hCoeffDeg i))).trans ?_
            have h1 := hDerivDegreeBound i
            have h2 : (Φ i).natDegree ≤ δ := by rw [hNormDeg]; exact hDegLe i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, hQEvalNeZero, hu0Bound⟩ := exists_nonvanishing_point Q hQNeZero D hQDeg
  have hCardLe : Fintype.card ι ≤ t := by omega
  have hDeltaLe : δ ≤ t := by omega
  have hGLe : G ≤ t := by omega
  have hFinrankLe : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have hDLe : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul hCardLe (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (hQEvalNeZero j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (hQEvalNeZero j).2).trans hDLe
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have hOneLeBase5 : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have hOneLeE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hOneLeBase5)
  set H' : ℝ := M ^ 6 * (1 + H) with hHReal
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    factorial_power_le_exp t δ G hDeltaLe hGLe H (M ^ 5) hH hN1 le_rfl
  have hHouseP : ∀ i k, house (evalAtIntegers L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    house_eval_coeff_triple_form_le u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have hHousePhi : ∀ i k, house (evalAtIntegers L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    house_integral_normalization_coeff_le u₀ _ B₀ hOneLeBase5 (hHouseP i) (hDegPos i) (hDegLe i) k
  have hl : ∀ i, house (evalAtIntegers L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (hDegPos i).trans (hDegLe i)
    calc house (evalAtIntegers L u₀ (l i)) ≤ B₀ := hHouseP i _
      _ ≤ B₀ ^ δ := le_self_pow₀ hOneLeBase5 (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ hOneLeE (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (evalAtIntegers L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have hPhiDeg : (Φ i).natDegree ≤ δ := by rw [hNormDeg]; exact hDegLe i
    have e : evalAtIntegers L u₀ (r i) = ((Φ i).map (evalAtIntegers L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (evalAtIntegers L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (house_resultant_le _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (hHousePhi i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (house_derivative_coeff_le u₀ _ _ (by positivity) (hHousePhi i) hPhiDeg k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := hDerivDegreeBound i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ hOneLeE hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => evalAtIntegers L u₀ (l i)) (fun i => evalAtIntegers L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have hHNonneg : 0 ≤ H' := by positivity
  obtain ⟨n, hnPos, hnLog, hConsequence2⟩ := (hC L (ι ⊕ ι) y).2 H' hHNonneg hy
  have hEvalNeZero : ∀ i, evalAtIntegers L u₀ (l i) ≠ 0 ∧ evalAtIntegers L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [hQDef, map_prod] at hu0Bound) i (Finset.mem_univ _)
    rw [map_mul] at h
    have hInj := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ hInj).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ hInj).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, hnPos, ?_, fun i => ?_⟩
  · refine hnLog.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast hFinrankLe
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [hHReal]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (hLeadNeZero i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [hNormDeg]; have := hDegPos i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨map_integers_has_integral_coeffs _, fun k => by rw [Polynomial.coeff_map]; exact map_integers_has_integral_coeffs _⟩, ?_,
      ⟨p.map (MvPolynomial.map (integersToAlgebraic L)), q.map (MvPolynomial.map (integersToAlgebraic L)),
        MvPolynomial.map (integersToAlgebraic L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact hDegLe i)
    · rw [eval_params_vars_map_eq]
      exact hConsequence2 (Sum.inl i) (hEvalNeZero i).1
    · rw [Polynomial.coeff_map]; exact map_integers_has_integral_coeffs _
    · rw [Polynomial.coeff_map]; exact map_integers_has_integral_coeffs _
    · have := congrArg (Polynomial.map (MvPolynomial.map (integersToAlgebraic L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [eval_params_vars_map_eq]
      exact hConsequence2 (Sum.inr i) (hEvalNeZero i).2

end PeriodLatticeRealization.UniformExplicitBoundsForm
