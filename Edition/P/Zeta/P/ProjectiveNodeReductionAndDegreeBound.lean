/- Reading edition
Transforms distinct projective integer nodes into bounded integer nodes and derives a
generic fiber degree bound involving node height, radius and squared filtration norms.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.D.DyadicFiberDegreeBound
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

def projectiveShiftMatrix (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] shear6

private def shiftedPointFactor (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def shiftedNodeProduct {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, shiftedPointFactor s (node v)

private def scaledReciprocalNode {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => shiftedNodeProduct node s / (c - s))

private def scaledInversionMatrix (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma chart_first_row_eval (x : OnePoint ℤ) (s : ℤ) :
    (intMatrixCast ℚ (projectiveShiftMatrix x)) 0 0 * (s : ℚ) + (intMatrixCast ℚ (projectiveShiftMatrix x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [projectiveShiftMatrix, intMatrixCast]
  | coe c => simp [projectiveShiftMatrix, intMatrixCast, shear6]; ring

private lemma shifted_point_factor_ne_zero {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : ArithmeticModel} (E : IntegralSupportData A k)
    (hLiftEq22 : ∀ v, E.mappedLift v = projectiveShiftMatrix (node v)) (hoff : E.IsAdapted ((s : ℚ), 1)) (v : Fin k) : shiftedPointFactor s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [LocalModels.Data2.ratio_scalar_descends, E.cast v, hLiftEq22 v] at h
  simp only at h
  rw [chart_first_row_eval] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [shiftedPointFactor]
  | coe c =>
    rw [hx] at h
    simp only [shiftedPointFactor, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma shiftedNodeProduct_ne_zero {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : ArithmeticModel} (E : IntegralSupportData A k)
    (hLiftEq22 : ∀ v, E.mappedLift v = projectiveShiftMatrix (node v)) (hoff : E.IsAdapted ((s : ℚ), 1)) : shiftedNodeProduct node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => shifted_point_factor_ne_zero node s E hLiftEq22 hoff v

private lemma node_sub_dvd_shiftedNodeProduct {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ shiftedNodeProduct node s := by
  have : shiftedPointFactor s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma transformedNodes_injective {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : shiftedNodeProduct node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (scaledReciprocalNode node s) := by
  intro v w h
  apply hinj
  unfold scaledReciprocalNode at h
  induction hWitness : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [hWitness, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_shiftedNodeProduct node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [hWitness, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_shiftedNodeProduct node s v c hWitness
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [hWitness, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_shiftedNodeProduct node s v c hWitness
      obtain ⟨q', hq'⟩ := node_sub_dvd_shiftedNodeProduct node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : shiftedNodeProduct node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : shiftedNodeProduct node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have hqNeZero : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ hqNeZero this
      have : c = c' := by omega
      rw [this]

private lemma abs_transformedNode_le {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : shiftedNodeProduct node s ≠ 0) (v : Fin k) :
    |scaledReciprocalNode node s v| ≤ ((shiftedNodeProduct node s).natAbs : ℤ) := by
  unfold scaledReciprocalNode
  induction hWitness : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := node_sub_dvd_shiftedNodeProduct node s v c hWitness
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma abs_shiftedNodeProduct_le {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((shiftedNodeProduct node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((shiftedNodeProduct node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, shiftedNodeProduct, Finset.abs_prod]
    calc ∏ v, |shiftedPointFactor s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction hWitness : node v using OnePoint.rec with
          | infty => simp [shiftedPointFactor]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [shiftedPointFactor, OnePoint.elim_some]
            have := hn v c hWitness
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def transformedGradedData {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) (s M : ℤ) (hM : M ≠ 0) : LocalModels.Data2 A.M k where
  g v := E.g v * scaledInversionMatrix s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [scaledInversionMatrix, Matrix.det_fin_two_of] using hM'
  pairwise_first_rows_independent := by
    intro v w hvw h
    apply E.pairwise_first_rows_independent hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, scaledInversionMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def affineSupportData {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    IntegralSupportData A k where
  g v := intMatrixCast ℚ (shear6 (n v))
  det v := by simp [intMatrixCast, shear6, Matrix.det_fin_two]
  pairwise_first_rows_independent := by
    intro v w hvw h
    apply hn.ne hvw
    simp [intMatrixCast, shear6] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  mappedLift v := shear6 (n v)
  cast _ := rfl
  one v := by simp [shear6, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, matrixHeight (shear6 (n v))
  bound v := Finset.single_le_sum (f := fun v => matrixHeight (shear6 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma genericFiber_eq_transformed_infty {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (hLiftEq22 : ∀ v, E.mappedLift v = projectiveShiftMatrix (node v)) (hoff : E.IsAdapted ((s : ℚ), 1)) :
    E.eval2 ((s : ℚ), 1) = (affineSupportData E (scaledReciprocalNode node s)
      (transformedNodes_injective node s (shiftedNodeProduct_ne_zero node s E hLiftEq22 hoff) hinj)).eval2 (1, 0) := by
  have hM := shiftedNodeProduct_ne_zero node s E hLiftEq22 hoff
  set E2 := affineSupportData E (scaledReciprocalNode node s) (transformedNodes_injective node s hM hinj) with hTwoLeE
  have hUnitPoint : E2.IsAdapted ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [LocalModels.Data2.ratio_scalar_descends, E2, affineSupportData, intMatrixCast, shear6]⟩
  rw [← E.toData2.supportFiltration_eval_of_adapted hoff, ← E2.toData2.supportFiltration_eval_of_adapted hUnitPoint]
  have hConjugateDetNeZero : (scaledInversionMatrix s (shiftedNodeProduct node s)).det ≠ 0 := by
    have hM' : (shiftedNodeProduct node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [scaledInversionMatrix, Matrix.det_fin_two_of] using hM'
  have h2 := LocalModels.support_genericFiber_changeCoordinates E.toData2 (transformedGradedData E s (shiftedNodeProduct node s) hM) (scaledInversionMatrix s (shiftedNodeProduct node s)) hConjugateDetNeZero
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (transformedGradedData E s (shiftedNodeProduct node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction hWitness : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, affineSupportData, transformedGradedData, E.cast v, hLiftEq22 v, hWitness, projectiveShiftMatrix, scaledReciprocalNode, scaledInversionMatrix, intMatrixCast, shear6,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := node_sub_dvd_shiftedNodeProduct node s v c hWitness
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hPushforwardEqQ : scaledReciprocalNode node s v = q := by simp [scaledReciprocalNode, hWitness, hq, Int.mul_ediv_cancel_left _ hc]
      have hSubNeZero : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, affineSupportData, transformedGradedData, E.cast v, hLiftEq22 v, hWitness, projectiveShiftMatrix, scaledInversionMatrix, intMatrixCast, shear6,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, affineSupportData, transformedGradedData, E.cast v, hLiftEq22 v, hWitness, projectiveShiftMatrix, scaledInversionMatrix, intMatrixCast, shear6,
          Matrix.mul_apply, Fin.sum_univ_two, hPushforwardEqQ, hq]
        field_simp
        ring
  have h3 := LocalModels.support_genericFiber_reindex_translate (transformedGradedData E s (shiftedNodeProduct node s) hM) E2.toData2 (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, affineSupportData, transformedGradedData]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, Filtration2.translate_zero] at h3
  rw [h3, h2]
  simp [scaledInversionMatrix]

private lemma log_shiftedNodeProduct_le {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : shiftedNodeProduct node s ≠ 0) :
    Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := abs_shiftedNodeProduct_le node s H hH hn
  push_cast at hb
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((shiftedNodeProduct node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((shiftedNodeProduct node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((shiftedNodeProduct node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((shiftedNodeProduct node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((shiftedNodeProduct node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem genericFiber_degree_le_projective : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.mappedLift v = projectiveShiftMatrix (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.IsAdapted ((s : ℚ), 1) →
      d.D (E.eval2 ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm2 (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, hConstantSpec⟩ := degree_fiber_bound
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn hLiftEq22 hR hR1 hoff
  have hM := shiftedNodeProduct_ne_zero node s E hLiftEq22 hoff
  have hNodeSpec := transformedNodes_injective node s hM hinj
  have hM1 : 1 ≤ (shiftedNodeProduct node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := hConstantSpec A d k (affineSupportData E (scaledReciprocalNode node s) hNodeSpec) (scaledReciprocalNode node s) (shiftedNodeProduct node s).natAbs R hk hNodeSpec hM1
    (fun v => abs_transformedNode_le node s hM v) (fun _ => rfl) hR hR1
  rw [genericFiber_eq_transformed_infty E node s hinj hLiftEq22 hoff]
  have hL := log_shiftedNodeProduct_le node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, norm2 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hLogTwoAbsNonneg : 0 ≤ Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((shiftedNodeProduct node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm2 (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm2 (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((shiftedNodeProduct node s).natAbs : ℝ)) * ∑ v, norm2 (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm2 (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((affineSupportData E (scaledReciprocalNode node s) hNodeSpec).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, norm2 ((affineSupportData E (scaledReciprocalNode node s) hNodeSpec).z v) ^ 2 = ∑ v, norm2 (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end NodeDegreeBounds

end ZetaTheory.Probabilistic
