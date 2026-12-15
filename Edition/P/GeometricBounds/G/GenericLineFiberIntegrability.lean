/- Reading edition
Proves via change of variables and Fubini that a finite integral over ℂⁿ⁺¹ restricts, for
almost every affine coefficient vector, to a finite weighted integral along the
corresponding graph fibers.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace generic_fiber_integrability_holds

lemma ofReal_norm_sq_mul_lintegral_affine (c d : ℂ) (hc : c ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ENNReal.ofReal (‖c‖ ^ 2) * ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ w, g w := by
  set f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ with hf
  have hDetEq : LinearMap.det f = ‖c‖ ^ 2 := by
    rw [hf, LinearMap.det_restrictScalars, LinearMap.det_mulLeft, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have hpos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hMapHaar := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := f) (by rw [hDetEq]; exact hpos.ne')
  have h1 : ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ x : ℂ, (fun y => g (y + d)) (f x) := by
    refine lintegral_congr fun x => ?_
    simp [hf, mul_comm]
  have hm : Measurable (fun y => g (y + d)) := hg.comp (measurable_add_const d)
  rw [h1, ← lintegral_map hm (LinearMap.continuous_of_finiteDimensional f).measurable, hMapHaar,
    lintegral_smul_measure, lintegral_add_right_eq_self (fun y => g y) d, hDetEq, smul_eq_mul,
    ← mul_assoc, abs_of_pos (inv_pos.2 hpos),
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

lemma setLIntegral_ball_affine_le (R : ℝ) (c d : ℂ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) ≤ ∫⁻ w, g w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2)
      ≤ ∫⁻ x, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ w, g w := by
        have hm : Measurable fun x => g (x * c + d) :=
          hg.comp ((measurable_id.mul_const c).add_const d)
        rw [lintegral_mul_const _ hm, mul_comm,
          ofReal_norm_sq_mul_lintegral_affine c d hc g hg]

lemma lintegral_pi_linear_combination_le (k : ℕ) (R : ℝ) (v : Fin (k + 1) → ℂ) (j : Fin (k + 1)) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ a, g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℂ).restrict (closedBall 0 R)) ≤
      (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) j
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) j).symm e
  set F : ComplexVec (k + 1) → ℝ≥0∞ := fun a => g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
  have hF : Measurable F := by
    refine (hg.comp ?_).mul_const _
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
  have hsum : ∀ (x : ℂ) (r : Fin k → ℂ), (∑ i, Fin.insertNth (α := fun _ => ℂ) j x r i * v i) =
      x * v j + ∑ i, r i * v (j.succAbove i) := by
    intro x r
    rw [Fin.sum_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding F,
    lintegral_prod_symm (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
  calc ∫⁻ r, ∫⁻ x, F (e.symm (x, r)) ∂ν ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ _r, (∫⁻ w, g w) ∂Measure.pi (fun _ : Fin k => ν) := by
        refine lintegral_mono fun r => ?_
        have : ∀ x, F (e.symm (x, r)) = g (x * v j + ∑ i, r i * v (j.succAbove i)) *
            ENNReal.ofReal (‖v j‖ ^ 2) := by
          intro x
          simp only [F, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [← hsum x r]
          rfl
        simp_rw [this]
        exact setLIntegral_ball_affine_le R (v j) _ g hg
    _ = (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
        rw [lintegral_const, Measure.pi_univ, mul_comm]
        simp [hν, Finset.prod_const]

lemma measurable_cons_affine_integrand (n : ℕ) (G : ComplexVec (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun p : ComplexVec (n + 1) × ComplexVec n =>
      G (Fin.cons (p.1 0 + ∑ i, p.1 (Fin.succ i) * p.2 i) p.2) *
        ENNReal.ofReal (1 + normSq2 p.2) := by
  refine (hG.comp (Continuous.measurable ?_)).mul ?_
  · exact Continuous.finCons (by fun_prop) continuous_snd
  · refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold normSq2
    fun_prop

lemma lintegral_fin_cons_iterated (n : ℕ) (G : ComplexVec (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : ComplexVec n, ∫⁻ w : ℂ, G (Fin.cons w z) = ∫⁻ y, G y := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm e
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding G, Measure.volume_eq_prod,
    lintegral_prod_symm (fun p => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← Fin.insertNth_zero']
  rfl

lemma lintegral_box_fiber_lt_top (n : ℕ) (G : ComplexVec (n + 1) → ℝ≥0∞) (hG : Measurable G)
    (hfin : ∫⁻ z, G z < ⊤) (R : ℝ) :
    ∫⁻ a in univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R), ∫⁻ z : ComplexVec n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + normSq2 z) < ⊤ := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  have hRestrictPi : (volume : Measure (ComplexVec (n + 1))).restrict
      (univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R)) = Measure.pi (fun _ => ν) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  set C : ℝ≥0∞ := (volume (closedBall (0 : ℂ) R)) ^ n with hC
  have hCNeTop : C ≠ ⊤ := (ENNReal.pow_lt_top measure_closedBall_lt_top).ne
  have hMeasSlice : ∀ z : ComplexVec n, Measurable fun w : ℂ => G (Fin.cons w z) := fun z =>
    hG.comp (Continuous.finCons continuous_id continuous_const).measurable
  have hInduction := measurable_cons_affine_integrand n G hG
  rw [hRestrictPi, lintegral_lintegral_swap (f := fun (a : ComplexVec (n + 1)) (z : ComplexVec n) =>
    G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + normSq2 z))
    hInduction.aemeasurable]
  have hInnerEq : ∀ z : ComplexVec n, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
      ENNReal.ofReal (1 + normSq2 z) ∂Measure.pi (fun _ => ν) ≤
        (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
    intro z
    set v : Fin (n + 1) → ℂ := Fin.cons 1 z with hvDef
    have hSumEq : ∀ a : ComplexVec (n + 1), a 0 + ∑ i, a (Fin.succ i) * z i = ∑ i, a i * v i := by
      intro a
      rw [Fin.sum_univ_succ]
      simp [hvDef]
    have hw : ENNReal.ofReal (1 + normSq2 z) = ∑ j, ENNReal.ofReal (‖v j‖ ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Fin.sum_univ_succ]
      simp [hvDef, normSq2]
    have hrw : ∀ a : ComplexVec (n + 1), G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + normSq2 z) =
          ∑ j, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := by
      intro a
      rw [hSumEq, hw, Finset.mul_sum]
    simp_rw [hrw]
    have hm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), Measurable fun a : ComplexVec (n + 1) =>
        G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := fun j _ =>
      ((hMeasSlice z).comp (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).mul_const _)).mul_const _
    rw [lintegral_finsetSum _ hm]
    calc ∑ j, ∫⁻ a, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2)
          ∂Measure.pi (fun _ => ν)
        ≤ ∑ _j : Fin (n + 1), C * ∫⁻ w, G (Fin.cons w z) :=
          Finset.sum_le_sum fun j _ => lintegral_pi_linear_combination_le n R v j _ (hMeasSlice z)
      _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
          simp [Finset.sum_const]
  calc ∫⁻ z, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + normSq2 z) ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ z : ComplexVec n, (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := lintegral_mono hInnerEq
    _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ y, G y) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ hCNeTop,
          lintegral_fin_cons_iterated n G hG]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hCNeTop.lt_top hfin)

end generic_fiber_integrability_holds

theorem generic_fiber_integrability_holds : GenericFiberIntegrability := by
  intro n G hG hfin
  have hMeasInt : Measurable fun a : ComplexVec (n + 1) => ∫⁻ z : ComplexVec n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + normSq2 z) :=
    (generic_fiber_integrability_holds.measurable_cons_affine_integrand n G hG).lintegral_prod_right'
  have hAeBound : ∀ R : ℕ, ∀ᵐ a : ComplexVec (n + 1),
      a ∈ univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R) →
        ∫⁻ z : ComplexVec n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
          ENNReal.ofReal (1 + normSq2 z) < ⊤ := by
    intro R
    have hlt := generic_fiber_integrability_holds.lintegral_box_fiber_lt_top n G hG hfin R
    exact (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)).1
      (ae_lt_top hMeasInt hlt.ne)
  filter_upwards [ae_all_iff.2 hAeBound] with a ha
  obtain ⟨R, hR⟩ := exists_nat_ge ‖a‖
  refine ha R ?_
  simp only [Set.mem_univ_pi, mem_closedBall, dist_zero_right]
  exact fun i => (norm_le_pi_norm a i).trans hR

end ArithmeticCore.MilnorWood2.Count2
