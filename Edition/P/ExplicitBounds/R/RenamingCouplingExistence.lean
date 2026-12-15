/- Reading edition
Shows that families with close laws admit a renaming making them coincide except on a
small-probability event, optionally preserving a coordinate set, and derives couplings
between box-law families and uniform samples.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.S.ScaleHypothesesAndApproxCertificates

open MeasureTheory
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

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
    (h : pairConsistencyIndicator.real {ω | rename2 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    FamilyDisagreementBound (renameFamily g Z) Z' π := by
  unfold FamilyDisagreementBound prob
  refine le_of_eq_of_le (congrArg pairConsistencyIndicator.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance law_isProbabilityMeasure {σ : Type} (Z : σ → IntRandomVariable) :
    IsProbabilityMeasure (jointLaw Z) := by
  unfold jointLaw
  infer_instance

theorem exists_renaming_coupling_on : ExistsRenamingCouplingOn := by
  intro σ _ Z Z' I π hDataZ hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CoordSlot) := fun _ _ e => funext fun α => hDataZ α e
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
  intro σ _ Z Z' π hDataZ hZ' hπ
  obtain ⟨g, hg⟩ := exists_renaming_coupling (PrimeCoordinates.Loc.stack hDataZ) (PrimeCoordinates.Loc.stack hZ')
  exact ⟨g, coupled_of_rename_prob_le g Z Z' π (hg.trans hπ)⟩

theorem exists_renaming_box_sample : ExistsRenamingBoxSample := by
  intro X x π hX hx
  have relativeMass := ScaleAssembly.loc_sample x
  obtain ⟨g, hg⟩ := exists_renaming_coupling relativeMass hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (total_variation_triangle _ (box_estimate_of_components x) _).trans ?_
  rw [total_variation_symm (box_estimate_of_components x)]
  linarith [ScaleAssembly.dependence_sample_nonpos hx, hX.2]

theorem exists_renaming_coupling_of_box_laws : ExistsRenamingCouplingOfBoxLaws := by
  intro σ _ Z Z' z π π' hDataZ hZ'
  refine exists_renaming_coupling2 Z Z' (π + π') hDataZ.1 hZ'.1 ?_
  refine (total_variation_triangle _ (Measure.pi fun α => box_estimate_of_components (z α)) _).trans ?_
  rw [total_variation_symm (Measure.pi fun α => box_estimate_of_components (z α))]
  exact add_le_add hDataZ.2 hZ'.2

end ArithBounds
