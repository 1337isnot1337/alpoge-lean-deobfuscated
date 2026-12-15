/- Reading edition
Extends automorphisms of the algebraic numbers, or of a polynomial ring on a transcendence
basis, to ring automorphisms of a larger field compatible with the given embedding.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Transcendence

open AbelianVarietyArithmetic
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : AlgNumbers →+* Ω}
variable [IsAlgClosed Ω]

theorem exists_ringAut_extending_mvPolynomial_aut [Algebra AlgNumbers Ω] {s : Set Ω} (hs : IsTranscendenceBasis AlgNumbers ((↑) : s → Ω))
    (τ : MvPolynomial s AlgNumbers ≃+* MvPolynomial s AlgNumbers) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_extension_of_ringAut (e : AlgNumbers →+* Ω) (σ : RingAut AlgNumbers) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis AlgNumbers Ω
  obtain ⟨ψ, h⟩ := exists_ringAut_extending_mvPolynomial_aut hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end Transcendence
