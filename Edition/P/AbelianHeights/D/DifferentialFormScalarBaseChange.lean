/- Reading edition
Shows that scalar relations between exterior forms persist under field extension by
applying the induced map on exterior powers of Kähler differentials.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma smul_comm_class_base_extension : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] smul_comm_class_base_extension

variable (g L K L' K') in
private def alternatingDifferentialMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j hvEq hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hvEq]) hij }

variable (g L K L' K') in
private def exteriorDifferentialMap : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (alternatingDifferentialMap g L K L' K')

private lemma exterior_differential_map_smul_wedge (c : K) (x : Fin g → K) :
    exteriorDifferentialMap g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, exteriorDifferentialMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [alternatingDifferentialMap]

theorem form_scalar_relation_base_change : formInScalarMultiple := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (exteriorDifferentialMap g L K L' K') h
  simp only [ImportedTopFormModel.tripleForm, ← smul_assoc, smul_eq_mul] at h'
  rw [exterior_differential_map_smul_wedge, exterior_differential_map_smul_wedge, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end ArithmeticCore.AbelianHeights2
