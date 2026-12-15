/- Reading edition
Characterizes membership in the trace dual of a nonzero fractional ideal as being an
integer combination of the trace-dual basis of the ideal's ℚ-basis.
-/

import Mathlib
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2.HeckeAnalysis.FourierTransform2

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem mem_traceDual_iff_int_combination (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ Deduction2.HeckeAnalysis.traceDual2 (M : Set K) ↔
      ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
        x = ∑ j, (k j : ℚ) • (basisOfFractionalIdeal K (Units.mk0 M hM)).traceDual j := by
  set I := Units.mk0 M hM with hI
  set b := basisOfFractionalIdeal K I with hb
  have hIM : ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) = (M : Set K) := by simp [hI]
  have hMemM : ∀ i, b i ∈ (M : Set K) := fun i => by
    rw [← hIM, ← mem_span_basisOfFractionalIdeal]
    exact Submodule.subset_span ⟨i, rfl⟩
  constructor
  · intro hx
    have hint : ∀ j, ∃ z : ℤ, b.traceDual.repr x j = z := by
      intro j
      obtain ⟨z, hz⟩ := hx (b j) (hMemM j)
      refine ⟨z, ?_⟩
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm, hz]
    choose k hk using hint
    refine ⟨k, ?_⟩
    conv_lhs => rw [← b.traceDual.sum_repr x]
    simp [hk]
  · rintro ⟨k, rfl⟩ a ha
    rw [← hIM, ← mem_span_basisOfFractionalIdeal] at ha
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
    refine ⟨∑ i, m i * k i, ?_⟩
    simp only [← Int.cast_smul_eq_zsmul ℚ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      map_sum, map_smul, Module.Basis.trace_mul_traceDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [← hb, Module.Basis.trace_mul_traceDual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    rfl

end Deduction2.HeckeAnalysis.FourierTransform2
