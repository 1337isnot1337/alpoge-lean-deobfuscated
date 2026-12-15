/- Reading edition
Proves the parameter change reduction from scheme inputs, using that the curve field is a
function field and separability of the transcendental parameters involved.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem parameter_change_reduction_proof : ParameterChangeReduction := by
  intro hSetup E _ _ C m t t' hm ht ht'
  have hf : IsFunctionField2 E C.field := (hSetup.curveFieldComparison E C).1
  have hsep := hSetup.separable2 E C.field hf.1
  have hTranscendental3 : ∀ u : C.field, Transcendental E u → IsSeparatingTranscendental E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (hTranscendental3 t' ht')).2 (D E C.field t)
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    have hSepComp := (hsep.2.2 t (hTranscendental3 t ht)).1
    have : (1 : C.field) = 0 := hSepComp (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have hPowSmul : power2 E m (D E C.field t) = d ^ m • power2 E m (D E C.field t') := by
    have h2 := ((hSetup.powers E C.field hf.1) t' m (hTranscendental3 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [power2, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ hDNeZero, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [hPowSmul, mul_smul]
  · rw [hSetup.basicInput E C σ m s t]
    exact hSetup.step9 E C.field hf σ m t' t s d hm ht' hd.symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
