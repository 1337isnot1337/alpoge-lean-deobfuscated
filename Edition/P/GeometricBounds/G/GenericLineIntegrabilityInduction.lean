/- Reading edition
Proves by induction on dimension that finite weighted masses remain finite along generic
lines, using continuity of the squared norm and monotonicity of the mass functional.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace generic_line_integrability_holds

theorem sum_norm_sq_nonneg6 {m : ℕ} (v : ComplexVec m) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem continuous_sqNorm {m : ℕ} : Continuous (normSq2 : ComplexVec m → ℝ) := by
  unfold normSq2
  fun_prop

theorem sqNorm_last_le {n : ℕ} (w : ComplexVec (n + 1)) :
    normSq2 (fun _ : Fin 1 => w (Fin.last n)) ≤ normSq2 w := by
  unfold normSq2
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem joinedRays_alpha_le {X : Type} {n : ℕ} (V : BranchedDomain X (n + 1))
    (L : ComplexVec (n + 1) × ComplexVec (n + 1)) (x : X) : (V.joinedRays L).α x ≤ V.α x := by
  show Real.log (1 + normSq2 (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + normSq2 (V.p x))
  have h0 := sum_norm_sq_nonneg6 (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := sqNorm_last_le (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem mass_mono {X : Type} {n : ℕ} (V : BranchedDomain X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.mass2 g ≤ V.mass2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end generic_line_integrability_holds

theorem generic_line_integrability_holds : LineIntegrabilityImplication := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [genericFlagFilter, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have hSlice := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.hAddition3 (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have hSliceEventually := hS (n + 1) X U _ hU hg hm
    rw [genericFlagFilter, Filter.eventually_bind]
    filter_upwards [hSlice.1, hSliceEventually] with a ha hLe4
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : ComplexVec (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have hTailContinuous : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + normSq2 (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (generic_line_integrability_holds.continuous_sqNorm.comp_continuousOn hTailContinuous)
      refine (hn.log fun x _ => ?_).mono hsub
      have := generic_line_integrability_holds.sum_norm_sq_nonneg6 (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have hSliceIntegralFinite : (U.slice a).mass2
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have hSliceIntegrandEq : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + normSq2 ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + normSq2 ((U.slice a).p x) := by
          have := generic_line_integrability_holds.sum_norm_sq_nonneg6 ((U.slice a).p x)
          linarith
        rw [Real.exp_add, BranchedDomain.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hSliceIntegrandEq]
      exact hLe4
    have key := ih X (U.slice a) _ (hSlice.2 a ha).1 hcont hSliceIntegralFinite
    filter_upwards [key] with L hLProperty
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (generic_line_integrability_holds.mass_mono _ fun x => ?_) hLProperty
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := generic_line_integrability_holds.joinedRays_alpha_le (U.slice a) L x
    push_cast
    linarith

end ArithmeticCore.MilnorWood2.Count2
