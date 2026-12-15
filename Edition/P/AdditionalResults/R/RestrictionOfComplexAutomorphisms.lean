/- Reading edition
Restricts a complex automorphism fixing an embedded subfield to an automorphism of the
algebraic numbers and verifies compatibility with the subfield embedding.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic
variable {p : Fin 6 → ℂ × ℂ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_restriction_to_algebraic (e : AlgNumbers →+* ℂ) {K : ComplexSubfield} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : absoluteGaloisGroup K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : AlgNumbers →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' AlgNumbers x) := fun x =>
    (ψ.restrictNormal_commutes AlgNumbers x).symm
  exact ⟨⟨(ψ.restrictNormal' AlgNumbers).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem comp_embedding_eq_of_fixes (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M AlgNumbers)) = e.comp (algebraMap M AlgNumbers) :=
  RingHom.ext fun z => hσ z z.2

end ThetaArithmetic.T
