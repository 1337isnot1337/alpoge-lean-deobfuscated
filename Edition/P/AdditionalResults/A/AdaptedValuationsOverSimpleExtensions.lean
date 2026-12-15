/- Reading edition
Studies an element subject to adapted valuation conditions in a field finite dimensional
over a simple extension of a characteristic zero field.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreTransportEntryVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.HomogeneousRatioRelation

open Polynomial IntermediateField CyclicIsogenyBounds.M.LegendreTransportValuations

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem adapted_valuation_criterion {ackermannBound2 K : Type} [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K]
    {s : K} (hK : FiniteDimensional ackermannBound2⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin ackermannBound2 {s}) y := by
  classical
  let A := Algebra.adjoin ackermannBound2 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton ackermannBound2 s⟩ : A) : ackermannBound2[X] →ₐ[ackermannBound2] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin ackermannBound2 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound2 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A ackermannBound2⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension ackermannBound2⟮s⟯ K
  have hPrimeValuation : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← to_add_valuation_nonneg_iff]
    refine hy (toAddValuation2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hPrimeValuation P (algebraMap ackermannBound2 A c)
      have h2 := hPrimeValuation P (algebraMap ackermannBound2 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap ackermannBound2 K c) * P.valuation K (algebraMap ackermannBound2 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap ackermannBound2 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [to_add_valuation_apply, negLogValue, this]; simp
    · rw [to_add_valuation_nonneg_iff]
      exact hPrimeValuation P ⟨s, Algebra.self_mem_adjoin_singleton ackermannBound2 s⟩
    · rw [to_add_valuation_apply, negLogValue, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end CyclicIsogenyBounds.X.HomogeneousRatioRelation
