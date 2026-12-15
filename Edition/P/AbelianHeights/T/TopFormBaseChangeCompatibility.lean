/- Reading edition
Constructs the base-change map on top exterior powers of Kähler differentials and shows
that two models with equal triple forms induce equal top forms after any base change.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerBaseChangeAlternating (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j hWitness hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hWitness]) hij

private def topFormBaseChange (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerBaseChangeAlternating (L := L) (L' := L') g)

private theorem topFormBaseChange_tripleForm [NumberField L] {g : ℕ} (m : ImportedTopFormModel L K g) :
    topFormBaseChange (L := L) (L' := L') (K' := K') g m.tripleForm = m.formIn2 L' K' := by
  rw [ImportedTopFormModel.tripleForm, ImportedTopFormModel.formIn2, map_smul, topFormBaseChange,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem formIn_eq_of_triple_eq : formInEqOfTripleEq := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← topFormBaseChange_tripleForm, ← topFormBaseChange_tripleForm, show m.tripleForm = m'.tripleForm from h]

end ArithmeticCore.AbelianHeights2
