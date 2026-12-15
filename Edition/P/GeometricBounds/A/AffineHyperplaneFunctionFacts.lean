/- Reading edition
Proves continuity, analyticity, a quadratic growth bound and a zero-set characterization
for an affine graph function, plus disc volume and tube integral bounds, bundling them.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace shiftOverlap_properties

open Hyperbolic2 (ComplexVec normSq2)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem sum_norm_sq_eq_head_add_tail {n : ℕ} (z : ComplexVec (n + 1)) :
    normSq2 z = ‖z 0‖ ^ 2 + normSq2 (Fin.tail z : ComplexVec n) := by
  simp [normSq2, Fin.sum_univ_succ, Fin.tail]

theorem continuous_shiftOverlap2 {n : ℕ} (a : ComplexVec (n + 1)) : Continuous (affineGraphEquation a) := by
  unfold affineGraphEquation; fun_prop

theorem analyticAt_shiftOverlap {n : ℕ} (a z : ComplexVec (n + 1)) : AnalyticAt ℂ (affineGraphEquation a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : ComplexVec (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : ComplexVec (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : ComplexVec (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem norm_shiftOverlap_sq_le {n : ℕ} (a z : ComplexVec (n + 1)) :
    ‖affineGraphEquation a z‖ ^ 2 ≤ (1 + normSq2 a) * (1 + normSq2 z) := by
  rw [sum_norm_sq_eq_head_add_tail a, sum_norm_sq_eq_head_add_tail z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := normSq2 (Fin.tail a : ComplexVec n)
  set Z := normSq2 (Fin.tail z : ComplexVec n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have hZDef : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖affineGraphEquation a z‖ ≤ q + p + S := by
    unfold affineGraphEquation
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, hZDef]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hANonneg : 0 ≤ A := by rw [hA]; positivity
  have hZNonneg : 0 ≤ Z := by rw [hZDef]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have hqNonneg : 0 ≤ q := norm_nonneg _
  set sqrtA := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : sqrtA ^ 2 = A := Real.sq_sqrt hANonneg
  have hSqrtZSq : sZ ^ 2 = Z := Real.sq_sqrt hZNonneg
  have hScaleNonneg7 : 0 ≤ sqrtA := Real.sqrt_nonneg _
  have hsZNonneg : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ sqrtA * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, hSqrtZSq]; exact hCS
  have h1 : ‖affineGraphEquation a z‖ ^ 2 ≤ (q + p + sqrtA * sZ) ^ 2 := by
    have := norm_nonneg (affineGraphEquation a z)
    gcongr
    linarith
  rw [← hsA, ← hSqrtZSq]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - sqrtA * q), sq_nonneg (p * sZ - sqrtA)]

theorem shift_eq_zero_iff_insert_tail_eq {n : ℕ} (a z : ComplexVec (n + 1)) : affineGraphEquation a z = 0 ↔ affineGraph a (Fin.tail z) = z := by
  unfold affineGraphEquation affineGraph
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem differentiable_copyIndex {n : ℕ} (a : ComplexVec (n + 1)) : Differentiable ℂ (affineGraph a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [affineGraph, Fin.cons_zero]; fun_prop
  · simp only [affineGraph, Fin.cons_succ]; fun_prop

theorem volume_ball_le (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem lintegral_tail_tube_le {n : ℕ} (a : ComplexVec (n + 1)) (G : ComplexVec n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖affineGraphEquation a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : ComplexVec n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : ComplexVec (n + 1) | ‖affineGraphEquation a z‖ < ε} :=
    (isOpen_lt (continuous_shiftOverlap2 a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × ComplexVec n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖affineGraphEquation a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, affineGraphEquation, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have hIntegralBound : ∀ η : ComplexVec n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact volume_ball_le _ _
  refine (lintegral_mono hIntegralBound).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end shiftOverlap_properties

theorem shiftOverlap_properties : AffineGraphEstimates := by
  intro n a
  exact ⟨fun z => ⟨shiftOverlap_properties.analyticAt_shiftOverlap a z, shiftOverlap_properties.norm_shiftOverlap_sq_le a z,
    shiftOverlap_properties.shift_eq_zero_iff_insert_tail_eq a z, shiftOverlap_properties.sum_norm_sq_eq_head_add_tail z⟩, shiftOverlap_properties.differentiable_copyIndex a,
    fun G ε => shiftOverlap_properties.lintegral_tail_tube_le a G ε⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
