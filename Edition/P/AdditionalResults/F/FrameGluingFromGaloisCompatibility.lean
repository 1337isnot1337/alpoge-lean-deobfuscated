/- Reading edition
Shows that Galois-compatible homomorphism coordinates for a self-map give the frame-gluing
conclusion, after lifting the relevant field automorphism and checking that
derivation-type differences vanish on generators.
-/

import P.AdditionalResults.D.DerivationsOnPeriodicPoints
import P.AdditionalResults.D.DegreeReductionForWedgeEquation
import P.AdditionalResults.L.LiftedDerivationWedgeEquation
import P.AdditionalResults.D.DescentOfMapsToSubfield
import P.AdditionalResults.R.RescalingPrimeFactorsToSupportedForm
import P.AdditionalResults.T.TranscendentalElementFromDiagonalDerivations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace SupplementaryConditions.ThetaHeights
open MvPolynomial hiding funext
open IntermediateField Matrix BoundContext
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem iterate_descent : IterateDescentStatement := fun k ι _ _ _ _ _ k₀ d e l F G hc hF hRelMass hG ⟨g, G', hGFactor, h1, h2, h3⟩ => by
  refine hF.conjugateDefinedOver_of_descent hc hGFactor fun c ⟨a, b, lt, p⟩ i => hc.mem_hom_iff_intertwines fun D hD => ?_
  have z : ∀ j, lexKey D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (coeff_coeffDerivation D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hRelMass.ne'
  have q : Function.IsPeriodicPt (weightedCopies F) n ((weightedCopies F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.hLipschitz D z c ((FrameReduction.conj hGFactor h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.conjugateDefinedOver_of_descent [Nontrivial ι] (l : Lift F x φ) (h : HomogeneousSelfMap d F) (hc : IsRelAlgClosed2 k₀)
    (hWitness : ∀ r ∈ embed2 x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, Corresponds k₀ D → ∃ E : RelativeDerivation Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (conjDerivation5 (RingEquiv.ofBijective φ (l.bijective2 h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (conjDerivation5 (RingEquiv.ofBijective φ (l.bijective2 h)) E - E) (v i) = 0)) : ConjugateDefinedOver k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have hDerivVanish : ∀ c, (conjDerivation5 (RingEquiv.ofBijective φ (l.bijective2 h)) E - E) (algebraMap k Ω c) = 0 := fun c => (conjDerivation_sub_eq_iff _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, hTransBound⟩ := l.presentedSubmodule h D E e1 fun r hr => by
    have := (conjDerivation_sub_eq_iff _ _ _ _).1 (derivation_eq_zero_of_isAlgebraic10 _ hDerivVanish (Set.forall_mem_range.2 (e2 hDerivVanish)) (hWitness r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.exists_linear_correction _ (fun i => coeffDerivation_isHomogeneous D (h.hom i)) u u1 hTransBound
  exact h.exists_matrix_of_derivation D η h1 h2
end

theorem frame_gluing_of_galois_compatible_coords : LiftDescentStatement := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l hWitness hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.conjugateDefinedOver_of_descent h hc hWitness fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (conjDerivation_sub_eq_iff _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem transcendental_orbit : TranscendentalOrbitStatement := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l hWitness hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : RelativeDerivation Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.conjugateDefinedOver_of_descent h hc hWitness fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (conjDerivation_sub_eq_iff _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, hScaledLe, i₀, hCubicBound⟩ := c
  obtain ⟨u, u1, hTransBound, hMonodromyZero⟩ := exists_transcendental_orbit ht s s0 hs ξ x1 hScaledLe i₀ hCubicBound
  exact .inr ⟨u, u1, hTransBound, hMonodromyZero (RingEquiv.ofBijective φ (l.bijective2 h)) (.refl k) φ.commutes hk, hMonodromyZero⟩

end
end SupplementaryConditions.ThetaHeights
