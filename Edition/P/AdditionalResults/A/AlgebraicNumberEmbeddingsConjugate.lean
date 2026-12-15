/- Reading edition
Proves that any two ring embeddings of the algebraic numbers into a characteristic zero
field differ by an automorphism of the algebraic numbers.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Transcendence

open AbelianVarietyArithmetic
variable {p : ℕ} [Fact p.Prime]

theorem exists_aut_intertwining_embeddings {Ω : Type} [Field Ω] [CharZero Ω] (e e' : AlgNumbers →+* Ω) :
    ∃ σ : RingAut AlgNumbers, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers Ω := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' AlgNumbers).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes AlgNumbers z⟩

end Transcendence
