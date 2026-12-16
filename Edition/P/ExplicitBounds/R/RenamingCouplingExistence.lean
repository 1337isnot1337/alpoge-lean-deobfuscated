/- Reading edition
Couples local or I-supported families within joint total variation π by renaming with
disagreement ≤ π (giving Renaming g.1 I on I). Couples ApproxUniform X (0 ≤ x) to
centeredCoord x 0 within π and two ApproxProductUniform families at z within π + π'.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.S.ScaleHypothesesAndApproxCertificates

open MeasureTheory
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

def ExistsRenamingCouplingOn : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable) (I : Finset CoordSlot)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CoordSlot)) → (∀ α, DependsOn (Z' α) (I : Set CoordSlot)) →
  totalVariationDistance (jointLaw Z) (jointLaw Z') ≤ π →
  ∃ g : finiteRenamingGroup, Renaming g.1 I ∧ FamilyDisagreementBound (renameFamily g Z) Z' π

def ExistsRenamingCoupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → totalVariationDistance (jointLaw Z) (jointLaw Z') ≤ π →
  ∃ g : finiteRenamingGroup, FamilyDisagreementBound (renameFamily g Z) Z' π

def ExistsRenamingBoxSample : Prop := ∀ (X : IntRandomVariable) (x π : ℝ), ApproxUniform X x π → 0 ≤ x →
  ∃ g : finiteRenamingGroup, prob (fun ω => rename2 g (PrimeCoordinates.centeredCoord x 0) ω ≠ X ω) ≤ π

def ExistsRenamingCouplingOfBoxLaws : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable)
  (z : σ → ℝ) (π π' : ℝ), ApproxProductUniform Z z π → ApproxProductUniform Z' z π' →
  ∃ g : finiteRenamingGroup, FamilyDisagreementBound (renameFamily g Z) Z' (π + π')

private theorem coupled_of_rename_prob_le {σ : Type} (g : finiteRenamingGroup) (Z Z' : σ → IntRandomVariable) (π : ℝ)
    (h : uniformProductMeasure.real {ω | rename2 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    FamilyDisagreementBound (renameFamily g Z) Z' π := by
  unfold FamilyDisagreementBound prob
  refine le_of_eq_of_le (congrArg uniformProductMeasure.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance isProbabilityMeasure_jointLaw {σ : Type} (Z : σ → IntRandomVariable) :
    IsProbabilityMeasure (jointLaw Z) := by
  unfold jointLaw
  infer_instance

theorem exists_renaming_coupling_on : ExistsRenamingCouplingOn := by
  intro σ _ Z Z' I π hZDependsOn hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CoordSlot) := fun _ _ e => funext fun α => hZDependsOn α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set CoordSlot) := fun _ _ e => funext fun α => hZ' α e
  have m := measurable_of_local ⟨I, d⟩
  have m' := measurable_of_local ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := PrimeCoordinates.exists_renaming_mismatch_le d d' (ε := π) fun A => by
    have := abs_sub_le_total_variation (jointLaw Z) (jointLaw Z') A
    rw [jointLaw, jointLaw, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, coupled_of_rename_prob_le g Z Z' π hoff⟩

theorem exists_renaming_coupling2 : ExistsRenamingCoupling := by
  intro σ _ Z Z' π hZLocal hZ' hπ
  obtain ⟨g, hg⟩ := exists_renaming_coupling (PrimeCoordinates.Loc.stack hZLocal) (PrimeCoordinates.Loc.stack hZ')
  exact ⟨g, coupled_of_rename_prob_le g Z Z' π (hg.trans hπ)⟩

theorem exists_renaming_box_sample : ExistsRenamingBoxSample := by
  intro X x π hX hx
  have hSampleLoc := ScaleAssembly.loc_sample x
  obtain ⟨g, hg⟩ := exists_renaming_coupling hSampleLoc hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (total_variation_triangle _ (integerBoxLaw x) _).trans ?_
  rw [total_variation_symm (integerBoxLaw x)]
  linarith [ScaleAssembly.tvDist_centeredCoord_box_nonpos hx, hX.2]

theorem exists_renaming_coupling_of_box_laws : ExistsRenamingCouplingOfBoxLaws := by
  intro σ _ Z Z' z π π' hZApproxProduct hZ'
  refine exists_renaming_coupling2 Z Z' (π + π') hZApproxProduct.1 hZ'.1 ?_
  refine (total_variation_triangle _ (Measure.pi fun α => integerBoxLaw (z α)) _).trans ?_
  rw [total_variation_symm (Measure.pi fun α => integerBoxLaw (z α))]
  exact add_le_add hZApproxProduct.2 hZ'.2

end ArithBounds
