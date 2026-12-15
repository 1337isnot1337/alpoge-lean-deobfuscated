/- Reading edition
Proves that equality of differential form expressions survives a compatible field
homomorphism applied to their coefficients and coordinate families.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

theorem wedge_equality_under_field_map : WedgeEqualityUnderFieldMap := by
  intro L K L' K' _ _ _ _ _ _ φ p t t' c y c' y' hφ h
  classical
  have hinj := (algebraMap L' K').injective
  choose liftFun2 hPhiEq23 using hφ
  let ψ : L →+* L' :=
    { toFun := liftFun2
      map_one' := hinj (by rw [hPhiEq23]; simp)
      map_mul' := fun a b => hinj (by rw [map_mul, hPhiEq23, hPhiEq23, hPhiEq23]; simp)
      map_zero' := hinj (by rw [hPhiEq23]; simp)
      map_add' := fun a b => hinj (by rw [map_add, hPhiEq23, hPhiEq23, hPhiEq23]; simp) }
  let _ : Algebra L L' := ψ.toAlgebra
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq (fun a => (hPhiEq23 a).symm)
  have _ : SMulCommClass L' K K' := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
  let M := KaehlerDifferential.map L L' K K'
  let G : Ω[K⁄L] [⋀^Fin p]→ₗ[K] ⋀[K']^p Ω[K'⁄L'] :=
    { ((exteriorPower.ιMulti K' p).toMultilinearMap.restrictScalars K).compLinearMap
        (fun _ => M) with
      map_eq_zero_of_eq' := fun v i j hvEq hij =>
        (exteriorPower.ιMulti K' p).map_eq_zero_of_eq (fun k => M (v k)) (by simp [hvEq]) hij }
  let F := exteriorPower.alternatingMapLinearEquiv G
  have key : ∀ (d : K) (z : Fin p → K),
      F (d • V.SchemeSetting2.wedgeD2 L p z) = φ d • V.SchemeSetting2.wedgeD2 L' p (φ ∘ z) := by
    intro d z
    rw [map_smul]
    simp only [V.SchemeSetting2.wedgeD2, F, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rw [← algebraMap_smul K']
    refine congrArg (algebraMap K K' d • ·) ?_
    show exteriorPower.ιMulti K' p (fun i => M (KaehlerDifferential.D L K (z i))) = _
    congr 1
    funext i
    exact KaehlerDifferential.map_D L L' K K' (z i)
  have hF : ∀ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
      F (wedgeSum L c y) = wedgeSum L' (φ ∘ c) (fun a => φ ∘ y a) := by
    intro t c y
    simp only [wedgeSum, map_sum, key]
    rfl
  rw [← hF, ← hF, h]

end ArithmeticCore.imports
