/- Reading edition
Rewrites the eighth moment over the 2-torus of the cubic exponential sum as an iterated
integral over the unit square, using continuity and explicit evaluation of the characters.
-/

module

public import P.Arithmetic.C.CubicVinogradovEighthMomentStatements
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting
open UnitAddTorus MeasureTheory

namespace IteratedIntegralForm

theorem mFourier_moment_curve_eq_exp (k : ℤ) (x t : ℝ) :
    mFourier ![k, k ^ 3] ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm
        ((x : UnitAddCircle), (t : UnitAddCircle))) =
      Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp [MeasurableEquiv.piFinTwo]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem integrable_of_continuous_torus {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_torus_eq_iterated {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      f ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm ((x : UnitAddCircle), (t : UnitAddCircle))) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => UnitAddCircle
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwo _).symm
  rw [← hp.integral_comp' f]
  have hi : Integrable (fun p => f (e.symm p)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_torus hf)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have h1 : ∀ u : UnitAddCircle, ∫ v, f (e.symm (u, v)) = ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle))) :=
    fun u => by simpa using (UnitAddCircle.intervalIntegral_preimage 0 fun v => f (e.symm (u, v))).symm
  simp_rw [h1]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    fun u => ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle)))).symm

theorem continuous_cubic_sum (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (cubicWeylSum I a) := by
  unfold cubicWeylSum
  fun_prop

end IteratedIntegralForm

theorem iterated_integral_form_holds : IteratedIntegralForm := by
  intro N a
  rw [IteratedIntegralForm.integral_torus_eq_iterated (f := fun z => ‖cubicWeylSum (Finset.Icc (-(N : ℤ)) N) a z‖ ^ 8)
    ((IteratedIntegralForm.continuous_cubic_sum _ a).norm.pow 8)]
  simp only [cubicWeylSum, IteratedIntegralForm.mFourier_moment_curve_eq_exp]

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
