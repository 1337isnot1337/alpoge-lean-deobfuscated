/- Reading edition
Shows that maps of geometric points induced by algebraic morphisms after base change
include the identity and are closed under composition, addition, and negation.
-/

import P.AdditionalResults.S.SixModuleStandaloneBundle
import P.AdditionalResults.A.AlgebraicPointMapOverCharacterization
import P.AdditionalResults.F.FiniteSupportOfGeometricPoints
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure

namespace Hypotheses

open NumberField AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : ComplexSubfield}

theorem isAlgebraicPointMap_id (A : AbelianVariety3 K) : IsAlgebraicPointMap (AddMonoidHom.id (GeometricPoint2 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem IsAlgebraicPointMap.comp {A : AbelianVariety3 K} {B : AbelianVariety3 F} {C : AbelianVariety3 M} {ψ : GeometricPoint2 B →+ GeometricPoint2 C}
    {φ : GeometricPoint2 A →+ GeometricPoint2 B} (hψ : IsAlgebraicPointMap ψ) (hφ : IsAlgebraicPointMap φ) : IsAlgebraicPointMap (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem IsAlgebraicPointMap.add {A : AbelianVariety3 K} {B : AbelianVariety3 F} {φ ψ : GeometricPoint2 A →+ GeometricPoint2 B} (hφ : IsAlgebraicPointMap φ)
    (hψ : IsAlgebraicPointMap ψ) : IsAlgebraicPointMap (φ + ψ) := by
  rw [PointMorphisms.isAlgebraicPointMap_iff_over] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem IsAlgebraicPointMap.neg2 {A : AbelianVariety3 K} {B : AbelianVariety3 F} {φ : GeometricPoint2 A →+ GeometricPoint2 B} (hφ : IsAlgebraicPointMap φ) :
    IsAlgebraicPointMap (-φ) := by
  rw [PointMorphisms.isAlgebraicPointMap_iff_over] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end Hypotheses
