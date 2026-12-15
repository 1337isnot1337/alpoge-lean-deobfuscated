/- Reading edition
Shows that a linear-combination property of derivations along an algebra section persists
after tensoring with an extension field Ω, using the product map with the identity.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.A.AnalyticChartsDerivationsAndDimension
import P.AdditionalResults.A.AnalyticIdentityChart
import P.AdditionalResults.A.AffineChartsAndValuationExtensions
import P.AdditionalResults.S.StandardEtaleComplexCoordinates
import P.AdditionalResults.A.AdditiveMapsAndRelativelyDenseSpans

namespace Hypotheses.ComplexUniformization

open AbelianVarietyArithmetic Filter Topology
section
open Polynomial ComplexPoints
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

end

section
open AnalyticLinearization Metric

end

section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem combination_tensor_base_change [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω] (o : S →ₐ[F] F)
    (h : ∀ a, LinearDerivativeRelation o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    LinearDerivativeRelation (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := LinearDerivativeRelation.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l => t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (LinearDerivativeRelation.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

end Hypotheses.ComplexUniformization
