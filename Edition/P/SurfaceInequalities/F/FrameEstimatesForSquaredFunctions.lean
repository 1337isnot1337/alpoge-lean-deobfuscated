/- Reading edition
Shows that squaring a function and doubling its positive exponent preserves the analytic
quantity, then derives frame estimates for both functions.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem mass_sq_double_exponent {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : embeddingMass σ (m * 2) (s ^ 2) t = embeddingMass σ m s t := by
  unfold embeddingMass
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem mem_range_of_algebraic_over_algClosure {L : Type} [Field L] [Algebra Qbar L] (x : L)
    (hx : IsAlgebraic Qbar x) :
    x ∈ (algebraMap Qbar L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible Qbar hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem frame_estimates_of_mass_le_one : TraceIntegralBoundStep := by
  intro hSetup hSK hSpanAux hMAux hExtension E K _ _ _ _ _ _ C j hDegBound F _ _ n P X σ m hResult hX φ hφ hMass
  obtain ⟨t, ht⟩ := hResult _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap Qbar K).comp (algebraMap E Qbar)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hDegBound.1 a).symm
  have : IsScalarTower E Qbar K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hSKSpec := (hSK.curveFieldComparison E C).1
  have htTransc : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic Qbar X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E Qbar).injective
    obtain ⟨c, hc⟩ := mem_range_of_algebraic_over_algClosure X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, hdSpec, -⟩ := hSpanAux E C t htTransc
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (hdSpec a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, embeddingMass σ m' (j ψ) X.x ≤ 1 →
      HasUnitTraceIntegralBound P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin Qbar (Set.range (algebraMap C.field K)) = ⊤ := hDegBound.2
    have hxRange : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have hHeightLeOne : embeddingMass (σ.comp (algebraMap E Qbar)) m' ψ t ≤ 1 := by
      rw [← hExtension E K C j hDegBound σ m' ψ t, ht]
      exact hψ
    exact hMAux E C.field hSKSpec K X d hadj hxRange hXD F n P σ m' ψ t hm' ht hResult hHeightLeOne
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ hMass, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, mass_sq_double_exponent σ m hm]
  exact hMass

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
