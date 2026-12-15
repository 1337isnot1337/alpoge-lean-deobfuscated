/- Reading edition
Defines the base change map on top exterior powers of Kähler differentials and shows it
respects scalars, Wronskian-type forms and model forms, giving compatibility of
proportionality after extending fields.
-/

module
public import P.AbelianHeights.T.ThetaWronskianRelationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerBaseChangeAlternating2 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exteriorPowerBaseChange : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerBaseChangeAlternating2 L K L' K')

private lemma topFormBaseChange_iotaMulti (v : Fin g → Ω[K⁄L]) :
    exteriorPowerBaseChange L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exteriorPowerBaseChange, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma topFormBaseChange_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exteriorPowerBaseChange L K L' K' (k • x) = algebraMap K K' k • exteriorPowerBaseChange L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma topFormBaseChange_wronskianForm (f : Fin (g + 1) → K) :
    exteriorPowerBaseChange L K L' K' (wedgeOfFunctions L f) =
      wedgeOfFunctions L' (fun j => algebraMap K K' (f j)) := by
  simp only [wedgeOfFunctions, map_sum, topFormBaseChange_smul, topFormBaseChange_iotaMulti, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma topFormBaseChange_modelForm [NumberField L] (m : ImportedTopFormModel L K g) :
    exteriorPowerBaseChange L K L' K' (m.formIn2 L K) = m.formIn2 L' K' := by
  rw [ImportedTopFormModel.formIn2, ImportedTopFormModel.formIn2, topFormBaseChange_smul, topFormBaseChange_iotaMulti]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem top_form_base_change : wedgeBaseChange := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← topFormBaseChange_wronskianForm L K L' K', h, topFormBaseChange_smul, topFormBaseChange_modelForm]

end ArithmeticCore.AbelianHeights2
