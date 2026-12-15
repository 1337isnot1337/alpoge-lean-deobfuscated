/- Reading edition
The dimension of the row product of two extended subspaces equals the field degree times a
finite sum over Galois automorphisms of intersection dimensions with conjugated subspaces.
-/

module
public import P.AuxiliaryBounds.G.GaloisActionOnFiltrations
public import P.AuxiliaryBounds.T.TraceDualGaloisAction
public import P.AuxiliaryBounds.T.TraceDualCoordinatesAndSubmoduleMaps
public import P.Auxiliary.B.BlockMatrixDimensionInvariance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.ConjugatePairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem dim_pairing_eq_card_mul_sum (S T : h.W.M.Sub Unit) :
    FiniteRankModel.size2 ((h.e Unit S).vectorTimesRow (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteRankModel.size2 (S ⊓ h.galoisAct3 σ Unit T) := by
  classical
  have hMatrixComp : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [SubmoduleModel.Sub.map, arithmeticAction_mul, Submodule.map_comp]
  have hSubProp : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [SubmoduleModel.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).vectorTimesRow (h.e Unit T)).map (TraceDualSubmodules.doubleLowerThreshold h.b) =
      SubmoduleModel.Sub.stack fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galoisAct3 σ Unit T) := by
    refine le_antisymm (TraceDualSubmodules.traceDual_map_le_iSup h S T) ?_
    calc (SubmoduleModel.Sub.stack fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galoisAct3 σ Unit T))
        = ((SubmoduleModel.Sub.stack fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galoisAct3 σ Unit T)).map
            (TraceDualSubmodules.traceDualMatrix h.b)).map (TraceDualSubmodules.doubleLowerThreshold h.b) := by
          rw [hMatrixComp, TraceDualSubmodules.doubleLower_mul_traceDualMatrix, hSubProp]
      _ ≤ _ := hmono _ (TraceDualSubmodules.map_galois_intersections_le h S T)
  rw [← ScalarExtension.dim_map_of_left_inverse (TraceDualSubmodules.traceDualMatrix_mul_doubleLower h.b) ((h.e Unit S).vectorTimesRow (h.e Unit T)), heq,
    FiniteRankModel.dim_prod, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.eqMap _

end ZeroEstimates.Field.ConjugatePairing
