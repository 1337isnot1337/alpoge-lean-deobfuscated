/- Reading edition
Proves the telescoping step from the norm and mean axioms by comparing cone coordinates
through a chart and using octic splittings obtained from pair expansions.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem weighted_mean_bound_of_inputs : WeightedMeanBoundOfInputs := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS hfProp hp hwProp
  have hMean := hA.mean L Ω t ht
  have hDegree := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have hSubProp : ∀ i, HasGaloisOrthonormalBasis τ (S i) := fun i => hDegree.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, mean2 p * w i ≤
      avgLogCovolume (ν i) ((S i).map (f i)) + (avgLogCovolume τ (S (i + 1)) - avgLogCovolume τ (S i)) := by
    intro i hi
    have q := hDegree.shift_div_gen_eq τ (f i) (S i) (hSubProp i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => quotientNorm2 (τ b) (f i) (S i)) ((S i).map (f i)) (hwProp i hi).1 q.1
    have hs : IsAdmissiblePlaceFunction (w i • p) := IsAdmissiblePlaceFunction.map₂ hMean.both (fun x _ => w i * x) (by simp) hp hp
    have hm := hMean.linear2.mono hMean.both hs d.1 fun b => by
      have := (hwProp i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [hMean.linear2.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (mean2 p) (w i)]
  have hsum : mean2 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, avgLogCovolume (ν i) ((S i).map (f i)) + (avgLogCovolume τ (S n) - avgLogCovolume τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => avgLogCovolume τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have hFinrankNonneg : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := hfProp (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end ArithmeticCore.ValuedFunctionFields.riemannRoch
