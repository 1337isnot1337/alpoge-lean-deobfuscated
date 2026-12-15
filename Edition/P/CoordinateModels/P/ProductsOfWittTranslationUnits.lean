/- Reading edition
Combines coordinatewise Witt units, controls their action on indicator filtrations and
measurable cells, and establishes eventual existence of the required geometric data for p
≠ 2.
-/

module

public import P.CoordinateModels.G.GaussianGeometricPointFromFiltrations
public import P.CoordinateModels.G.GaussianIntervalGradingAndLift
public import P.CoordinateModels.T.TransportOfWittActionApproximations
import P.CoordinateModels.W.WittFormsOfFixedSlotDegree
import P.CoordinateModels.G.GeometricCellProjections

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem indicator_insert {β : σ} {T : Finset σ} (h : β ∉ T) : ratIndicator (insert β T) = Pi.single β 1 + ratIndicator T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [ratIndicator, e, h]
  · simp [ratIndicator, e]

namespace GaussianFiltrationData
variable (d : GaussianFiltrationData ζ κ j E)

private theorem indicator_filtration_insert (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    shearedFiltration ζ j E z (ratIndicator (insert β T)) 0 = (d.shearedGrading β (z β)).up ⊞₂ shearedFiltration ζ j E z (ratIndicator T) 0 := by
  rw [← d.shearedFiltration_single_left, ← d.shearedFiltration_add, indicator_insert h, add_zero]

include d in
private theorem indicator_filtration_congr {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    shearedFiltration ζ j E z (ratIndicator T) 0 = shearedFiltration ζ j E z' (ratIndicator T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.perm_apply_eq_of_fixes_torsion z fun _ => le_rfl).trans (d.perm_apply_eq_of_fixes_torsion z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.indicator_filtration_insert z hβ, d.indicator_filtration_insert z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem restrictedStabilizer (β β' : σ) (h : β ≠ β') (w w') :
    (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').up ∧ (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').down2 := d.sheared_gradings_cancel_of_ne h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c)

private def translationUnitProd (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : (Compatibility W.M)ˣ :=
  orderedUnitProd d.restrictedStabilizer (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem translationUnitProd_val (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : (translationUnitProd u ξ).1 = orderedProd fun β => ((u β).U (ξ β)).1 := rfl
private theorem translationUnitProd_inv_val (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : (translationUnitProd u ξ)⁻¹.1 = orderedProd fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem translationUnitProd_zero : translationUnitProd u 0 = 1 := Units.ext (by simp only [translationUnitProd_val, Pi.zero_apply, WittOperatorExpansion.U_zero]; exact orderedProd_one)

private theorem orderedProd_weighted_coeff_bound {f : σ → WittVector p (PrimeFieldClosure2 p) → Compatibility W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → Compatibility W.M}
    (hf : ∀ β ξ, Over (d.shearedGrading β) (f β ξ)) (inducedMap : ∀ β, weightedCoeffBound (d.shearedGrading β 0) D (f β) (co β)) :
    d.interp.HasGradedPolynomialBlocks D fun ξ => orderedProd fun β => f β (ξ β) := fun k k' => by
  have cell := d.interp.weight_cell_proj_of_coord_steps d.roundedOppositePair_C.cell_up_fst d.roundedOppositePair_C.cell_down_fst D
  have pr : ∀ (k : σ → ℤ) β, Over (d.shearedGrading β) ((d.shearedGrading β 0).prob p D (k β)) := fun _ _ => .subst_computed_inputs 0 _
  obtain ⟨x, wt, val⟩ := list_prod_mem_forms_sum (fun β => (inducedMap β).block_mem_single_slot_forms (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, orderedProd_mul_orderedProd d.restrictedStabilizer (pr k') fun β => hf β _,
      orderedProd_mul_orderedProd d.restrictedStabilizer (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem translationUnitProd_stab {S : W.M.Sub Unit} (h : ∀ β w, (d.shearedGrading β w).IsCellSplit S) (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) :
    Stab (translationUnitProd u ξ).1 S := stab_list_prod (fun β => (u β).stab_of_cellSplit _ (h β)) _

private theorem translationUnitProd_commute_sum_proj (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (translationUnitProd u ξ).1 (d.interp.e (lowerUnit ⁻¹' F)) :=
  d.interp.commute_cell_proj_of_stab (measurable_coordSum hF) (translationUnitProd_stab u (fun β w => d.sheared_split_coord_sum_cell β w hF) ξ)
    (translationUnitProd_stab u (fun β w => d.sheared_split_coord_sum_cell β w hF.compl) ξ)

private theorem translationUnitProd_map_second_cell (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).mapEnd (translationUnitProd u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.roundedOppositePair_C.cell_up_snd, ← d.shearedFiltration_single_right 0]
  exact eq_of_le_of_dim_le (translationUnitProd_stab u (fun β' w => d.cancelsOnSteps_of_adapted β' w 0 rfl a) ξ) (dim_endoMap_unit _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem translationUnitProd_defect_isEigen (ξ ε : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) :
    IsEigen ((translationUnitProd u ε)⁻¹ * (translationUnitProd u ξ)⁻¹ * translationUnitProd u (ξ + ε)).1 (d.shearedGrading β 0).up (d.shearedGrading β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) β, Over (d.shearedGrading β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).inv2
  rw [Units.val_mul, Units.val_mul, translationUnitProd_inv_val, translationUnitProd_inv_val, translationUnitProd_val, orderedProd_mul_orderedProd d.restrictedStabilizer (inv ε) (inv ξ),
    orderedProd_mul_orderedProd d.restrictedStabilizer (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine isEigen_list_prod (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (approx_unitAction_iff.1 ((u β').spliceComm (ξ β') (ε β'))).1
  · have admissibleMultiplicityFamilies := fun a w => (d.sheared_gradings_cancel_of_ne h w 0).1 a
    refine (IsEigen.of_stab fun a => ?_).mono (by positivity)
    exact (((u β').related_inv _ (admissibleMultiplicityFamilies a)).mul ((u β').related_inv _ (admissibleMultiplicityFamilies a))).mul ((u β').stab_of_cellSplit _ (admissibleMultiplicityFamilies a))

private theorem single_translation_indicator_isEigen {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : IsEigen ((u β).U (z' β)).1 (shearedFiltration ζ j E z (ratIndicator T) 0) (shearedFiltration ζ j E z' (ratIndicator T) 0) (c / (p : ℝ) ^ D) := by
  have combined_hypotheses : ∀ T : Finset σ, β ∉ T → IsEigen ((u β).U (z' β)).1 (shearedFiltration ζ j E z (ratIndicator T) 0) (shearedFiltration ζ j E z' (ratIndicator T) 0) 0 :=
    fun T hT => by
    rw [d.indicator_filtration_congr (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .of_stab fun a => (u β).stab_of_cellSplit _ fun w => d.cancelsOnSteps_of_adapted β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.indicator_filtration_insert z (T.notMem_erase β), d.indicator_filtration_insert z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (approx_unitAction_iff.1 ((u β).pt (z' β))).1.box (combined_hypotheses _ (T.notMem_erase β))
  · exact (combined_hypotheses T hβ).mono (by positivity)

private theorem list_translation_indicator_isEigen (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    IsEigen (l.map fun β => ((u β).U (z β)).1).prod (shearedFiltration ζ j E 0 (ratIndicator T) 0)
      (shearedFiltration ζ j E (fun β => if β ∈ l then z β else 0) (ratIndicator T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using IsEigen.of_stab fun a => Stab.one2 ((shearedFiltration ζ j E 0 (ratIndicator T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := single_translation_indicator_isEigen u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem integer_translation_isEigen (z : σ → ℤ) (T : Finset σ) : IsEigen (translationUnitProd u (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)).1 (shearedFiltration ζ j E 0 (ratIndicator T) 0)
    (shearedFiltration ζ j E z (ratIndicator T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := list_translation_indicator_isEigen u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end GaussianFiltrationData

theorem GaussianFiltrationData.exists_eventual_translation_data (d : GaussianFiltrationData ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (ApproximateWittAction d.interp D c) := by
  choose c hc using fun β => exists_eventually_mapped_witt_witness hp (d.b.X β) (d.b.size2 β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := translationUnitProd u
            zero := translationUnitProd_zero u
            poly := orderedProd_weighted_coeff_bound (fun β => (u β).over) fun β => (u β).blockOfSubmodules
            inv3 := orderedProd_weighted_coeff_bound (fun β ξ => ((u β).over ξ).inv2) fun β => (u β).hInvCoeffBound
            over2 := fun ξ _ => translationUnitProd_commute_sum_proj u ξ
            compat4 := translationUnitProd_map_second_cell u
            spliceComm := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ integer_translation_isEigen u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.roundedOppositePair_C.cell_up_fst β a)).trans_le
    ((translationUnitProd_defect_isEigen u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.roundedOppositePair_C.cell_up_fst β _).symm)

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
