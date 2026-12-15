/- Reading edition
Proves that injective coordinate selection preserves joint nondegeneracy and extends the
sphere cap point coordinates by a jointly nondegenerate family of residue vectors.
-/

module
public import P.AuxiliaryBounds.C.CapIterationAuxiliaryLemmas
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.CoordinateNondegeneracy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
  {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}

theorem nondegenerate_of_injective_reindex2 {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {coordFamily2 : ∀ γ, SampleDomain → C γ} (h : Uniform2 fun o γ => coordFamily2 γ o) {f : κ → ι} (hf : Function.Injective f) :
    Uniform2 fun o α => coordFamily2 (f α) o := by
  classical
  have h₀ := Locality.nondegenerate_comp_equiv h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := Locality.nondegenerate_fst_of_pair h₀
  exact Locality.nondegenerate_comp_equiv h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem level_pointMap_nondegenerate (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) :
    letI := U.lv.modulusNeZero; Uniform2 (fun o γ => U.lv.copyPoints γ o) := by
  letI := U.lv.modulusNeZero
  exact Locality.nondegenerate_fst_of_pair U.lv.nondegenerate

open Classical in
theorem selected_pointMap_nondegenerate (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) {f : κ → CopyIndex2 κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.modulusNeZero; Uniform2 (fun o α => U.lv.copyPoints (f α) o) := by
  letI := U.lv.modulusNeZero
  exact nondegenerate_of_injective_reindex2 (coordFamily2 := fun γ => U.lv.copyPoints γ) (level_pointMap_nondegenerate U) hf

open Classical in
theorem exists_disjoint_uniform_copy (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.modulusNeZero; ∃ W : κ → SampleDomain → ResidueVector w.D ω, Uniform2 (fun o => ((fun γ => U.lv.copyPoints γ o), (fun α => W α o))) := by
  letI := U.lv.modulusNeZero
  obtain ⟨E, hE, hI⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (κ → ResidueVector w.D ω) (level_pointMap_nondegenerate U).1
  exact ⟨fun α o => E o α, nondegenerate_pair_iff.2 ⟨level_pointMap_nondegenerate U, hE, hI.symm⟩⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.CoordinateNondegeneracy
