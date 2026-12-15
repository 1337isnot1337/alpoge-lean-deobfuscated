/- Reading edition
Establishes closure of jointly nondegenerate residue families under extending by an option
index, removing a single index, and indexing by an empty type.
-/

module
public import P.Zeta.S.StageChainCompatibilityPredicates
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_base_change_representation (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, SampleDomain → ResidueVector E.w.D (q (some z))) (hX : E.jointlyNondegenerate X) :
    ∃ X' : ∀ z, SampleDomain → ResidueVector E.w.D (q z), E.jointlyNondegenerate X' ∧ ∀ z, X' (some z) = X z := by
  have hXLoc : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, hIndepWX⟩ := exists_nondegenerate_indep (ResidueVector E.w.D (q none)) hXLoc
  have hPairWXNondeg : Uniform2 (pair2 W (fun o (z : ι) => X z o)) := nondegenerate_pair_iff.2 ⟨hW, hX, hIndepWX⟩
  have h := Locality.nondegenerate_comp_equiv hPairWXNondeg (Equiv.piOptionEquivProd (β := fun z => ResidueVector E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => ResidueVector E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem joint_nondegenerate_erase (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hX : E.jointlyNondegenerate X) (x : ι) :
    E.jointlyNondegenerate (fun z : {z // z ≠ x} => X z.1) := by
  have h := Locality.nondegenerate_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => ResidueVector E.w.D (q z)))
  exact Locality.nondegenerate_fst_of_pair (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem joint_nondegenerate_of_isEmpty (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) : E.jointlyNondegenerate X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : SampleDomain, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [prob, hc]

end ZetaTheory.ZeroDensityData2.StageChainGram

end
