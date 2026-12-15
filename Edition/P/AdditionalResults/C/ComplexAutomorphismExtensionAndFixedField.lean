/- Reading edition
Extends automorphisms of embedded fields to the complex numbers using transcendence bases
and characterizes the elements fixed over an algebraically closed subfield.
-/

import Mathlib

namespace ThetaArithmetic.T

open Complex Matrix Filter Topology FreeAbelianGroup
section
variable {k : Type} [Field k]

theorem extend_transcendence_polynomial_aut [Algebra k ℂ] {s : Set ℂ} (hs : IsTranscendenceBasis k ((↑) : s → ℂ))
    (τ : MvPolynomial s k ≃+* MvPolynomial s k) : ∃ ψ : RingAut ℂ, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → ℂ) q) = MvPolynomial.aeval ((↑) : s → ℂ) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem extend_field_aut_to_complex (e : k →+* ℂ) (σ : RingAut k) : ∃ ψ : RingAut ℂ, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k ℂ
  obtain ⟨ψ, h⟩ := extend_transcendence_polynomial_aut hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

variable [IsAlgClosed k] (e : k →+* ℂ)

theorem mem_range_of_is_algebraic {x : ℂ} (h : @IsAlgebraic k ℂ _ _ e.toAlgebra x) : x ∈ e.range :=
  let _ := e.toAlgebra
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

theorem mem_range_of_fixed_by_all_aut {x : ℂ} (h : ∀ ψ : RingAut ℂ, (∀ a, ψ (e a) = e a) → ψ x = x) : x ∈ e.range := by
  let := e.toAlgebra
  by_contra hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x})
    (algebraicIndependent_unique_type_iff.2 fun ha => hx (mem_range_of_is_algebraic e ha))
  let τ : MvPolynomial s k →ₐ[k] MvPolynomial s k := MvPolynomial.aeval fun i => -MvPolynomial.X i
  have inv : τ.comp τ = AlgHom.id _ _ := MvPolynomial.algHom_ext fun i => by simp [τ]
  obtain ⟨ψ, hψ⟩ := extend_transcendence_polynomial_aut hs (AlgEquiv.ofAlgHom τ τ inv inv).toRingEquiv
  have a : ψ x = -x := by simpa [τ] using! hψ (MvPolynomial.X ⟨x, hxs rfl⟩)
  rw [h ψ fun a => by simpa [τ] using! hψ (MvPolynomial.C a), self_eq_neg] at a
  exact hx ⟨0, by rw [a, map_zero]⟩

end

end ThetaArithmetic.T
