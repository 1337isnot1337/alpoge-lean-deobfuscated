/- Reading edition
Constructs local expansion data over a Galois number field from an algebra with a degree
theory of bounded level, exactness, Frobenius data, and auxiliary input, matching the
given algebra and degree.
-/

module
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.AuxiliaryBounds.F.FieldExtensionDataExistence
public import P.AuxiliaryBounds.L.LocalIdempotentsAndResidueDegree
public import P.ZeroEstimates.P.PlaceIsomorphismActionCompat

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

theorem exists_localExpansionData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticModel) (deg : DegreeTheory A)
    (additionLawsExistIff : deg.DegreeEstimates 2000) (exact : FiltrationPreservesJoins A) (frob : FrobeniusInvariantReductionDim A) (input : scalarExtensionExists) :
    ∃ h : LocalExpansionData L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, hExt⟩ := Ext.exists_extension_of_galois L A deg additionLawsExistIff exact frob input
  refine ⟨{ toExt := E
            matrixBlock := E.embeddingGridGeometry
            res := E.embeddingReduction
            approx9 := ?_
            localAction := fun p => (E.embeddingPrimeData p).a
            action_frobenius_lift_comm := ?_
            act_iso_map_comm := ?_
            frobenius_sup := ?_
            base_change3 := fun P s hs {_ _} _ _ t S => E.sum_tau_le_localMapDefect P s hs t S }, hA, hExt⟩
  · intro p κ _ _ S
    exact E.reduceSub_decEq_irrel p.1.ι _ _ S
  · intro p g κ _ S
    exact E.lift_sub_equivariant p (E.embeddingPrimeData p).placeData (E.embeddingPrimeData p).ε (E.embeddingPrimeData p).hε (E.embeddingPrimeData p).hkAux4 (E.embeddingPrimeData p).hε0
      (E.embeddingPrimeData p).hu (E.embeddingPrimeData p).hu' (E.embeddingPrimeData p).hcard (E.embeddingPrimeData p).a (E.embeddingPrimeData p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact ScalarStableDescent.act_iso_map_comm (E.embeddingPrimeData p).placeData (E.A.localAction p.1.P) (E.embeddingPrimeData p).a (E.embeddingPrimeData p).ha g t S hS
  · intro p U hU U' hU'
    exact E.lift_sub_sup p (E.embeddingPrimeData p).placeData (E.embeddingPrimeData p).ε (E.embeddingPrimeData p).hε (E.embeddingPrimeData p).hkAux4 (E.embeddingPrimeData p).hε0
      (E.embeddingPrimeData p).hu (E.embeddingPrimeData p).hu' (E.embeddingPrimeData p).hcard U U' hU hU'

end ZeroEstimates.Field
