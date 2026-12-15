/- Reading edition
Combines existence and uniqueness of primitive representatives with conductor invariance
and factorization to obtain a bijection for bounded conductor.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

private lemma short_weierstrass_curve_discriminant (A B : ℤ) : (shortWeierstrassCurve A B).Δ = -16 * (discriminantForm A B : ℚ) := by
  simp only [shortWeierstrassCurve, discriminantForm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma conductor_eq_of_class_eq (hinv : ConductorVariableChangeInvariance)
    {E E' : WeierstrassCurve ℚ} (h : rationalCurveClass E = rationalCurveClass E') :
    importedConductor E = importedConductor E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem class_bijection_of_primitive_models : ClassBijectionFromPrimitiveModels := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨hPrim6, hD, hX⟩
    refine ⟨shortWeierstrassCurve A B, rfl, ?_, ?_⟩
    · rw [short_weierstrass_curve_discriminant]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B hPrim6 hD]
  · rintro ⟨A, B⟩ ⟨hPrim6, -, -⟩ ⟨A', B'⟩ ⟨hReductionB, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' hPrim6 hReductionB h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, hPrim6, hD, hEq⟩ := hex E hE
    refine ⟨(A, B), ⟨hPrim6, hD, ?_⟩, hEq⟩
    rwa [← hfac A B hPrim6 hD, conductor_eq_of_class_eq hinv hEq]

end ArithmeticResults.ConductorCount2
