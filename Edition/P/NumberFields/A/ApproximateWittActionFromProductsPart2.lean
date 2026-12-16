/- Reading edition
Constructs an approximate Witt action from ordered products of coordinate operators and
verifies polynomial bounds, cell preservation, additive defects, and integer translation
estimates.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart2
import P.CoordinateModels.W.WittFormsOfFixedSlotDegree
import P.CoordinateModels.G.GeometricCellProjections

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields MetricCone
open FiniteRankModel SubmoduleModel AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : GrowthScaleModels.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem rat_indicator_insert {β : σ} {T : Finset σ} (h : β ∉ T) : finsetIndicator (insert β T) = Pi.single β 1 + finsetIndicator T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [finsetIndicator, e, h]
  · simp [finsetIndicator, e]

private theorem sheared_filtration_indicator_insert (d : GaussianFiltrationData ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    shearedFiltration ζ j E z (finsetIndicator (insert β T)) 0 = (d.shearedGrading β (z β)).up ⊞₂ shearedFiltration ζ j E z (finsetIndicator T) 0 := by
  rw [← d.shearedFiltration_single_left, ← d.shearedFiltration_add, rat_indicator_insert h, add_zero]

private theorem sheared_filtration_congr_on_indicator (d : GaussianFiltrationData ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    shearedFiltration ζ j E z (finsetIndicator T) 0 = shearedFiltration ζ j E z' (finsetIndicator T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.shearedFiltration_eq_unshifted_of_le z fun _ => le_rfl).trans (d.shearedFiltration_eq_unshifted_of_le z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [sheared_filtration_indicator_insert d z hβ, sheared_filtration_indicator_insert d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem distinct_gradings_cancel_on_steps (d : GaussianFiltrationData ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').up ∧ (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').down2 := d.sheared_gradings_cancel_of_ne h w w'

section Product
variable {d : GaussianFiltrationData ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c)

private def wittOperatorProduct (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : (EndomorphismAlgebra W.M)ˣ :=
  orderedUnitProd (distinct_gradings_cancel_on_steps d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem witt_operator_product_val (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) :
    (wittOperatorProduct u ξ).1 = orderedProd fun β => ((u β).U (ξ β)).1 := rfl

private theorem witt_operator_product_inv_val (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) :
    (wittOperatorProduct u ξ)⁻¹.1 = orderedProd fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem witt_operator_product_zero : wittOperatorProduct u 0 = 1 :=
  Units.ext (by simp only [witt_operator_product_val, Pi.zero_apply, WittOperatorExpansion.U_zero]; exact orderedProd_one)

private theorem has_graded_polynomial_blocks_ordered_prod {f : σ → WittVector p (PrimeFieldClosure2 p) → EndomorphismAlgebra W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → EndomorphismAlgebra W.M}
    (hf : ∀ β ξ, Over (d.shearedGrading β) (f β ξ)) (inducedMap : ∀ β, WittPolyExpansion (d.shearedGrading β 0) D (f β) (co β)) :
    d.toGeometricPoint.HasGradedPolynomialBlocks D fun ξ => orderedProd fun β => f β (ξ β) := fun k k' => by
  have cell := d.toGeometricPoint.weight_cell_proj_of_coord_steps d.isCoordCellDecomposition_C.cell_up_fst d.isCoordCellDecomposition_C.cell_down_fst D
  have pr : ∀ (k : σ → ℤ) β, Over (d.shearedGrading β) ((d.shearedGrading β 0).floorProjection p D (k β)) := fun _ _ => .of_evalCalc 0 _
  obtain ⟨x, wt, val⟩ := list_prod_mem_forms_sum (fun β => (inducedMap β).block_mem_single_slot_forms (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, orderedProd_mul_orderedProd (distinct_gradings_cancel_on_steps d) (pr k') fun β => hf β _,
      orderedProd_mul_orderedProd (distinct_gradings_cancel_on_steps d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem witt_operator_product_stabilizes {S : W.M.Sub Unit} (h : ∀ β w, (d.shearedGrading β w).IsCellSplit S)
    (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : Stab (wittOperatorProduct u ξ).1 S :=
  stab_list_prod (fun β => (u β).stab_of_cellSplit _ (h β)) _

private theorem witt_product_commutes_lower_projection (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (wittOperatorProduct u ξ).1 (d.toGeometricPoint.e (coordSum ⁻¹' F)) :=
  d.toGeometricPoint.commute_cell_proj_of_stab (measurable_coordSum hF) (witt_operator_product_stabilizes u (fun β w => d.sheared_split_coord_sum_cell β w hF) ξ)
    (witt_operator_product_stabilizes u (fun β w => d.sheared_split_coord_sum_cell β w hF.compl) ξ)

private theorem witt_product_fixes_lower_cell (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).mapEnd (wittOperatorProduct u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.isCoordCellDecomposition_C.cell_up_snd, ← d.shearedFiltration_single_right 0]
  exact eq_of_le_of_dim_le (witt_operator_product_stabilizes u (fun β' w => d.cancelsOnSteps_of_adapted β' w 0 rfl a) ξ) (dim_endoMap_unit _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem witt_product_add_defect_is_eigen (ξ ε : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) :
    EndoShift ((wittOperatorProduct u ε)⁻¹ * (wittOperatorProduct u ξ)⁻¹ * wittOperatorProduct u (ξ + ε)).1 (d.shearedGrading β 0).up (d.shearedGrading β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) β, Over (d.shearedGrading β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).inv2
  rw [Units.val_mul, Units.val_mul, witt_operator_product_inv_val, witt_operator_product_inv_val, witt_operator_product_val,
    orderedProd_mul_orderedProd (distinct_gradings_cancel_on_steps d) (inv ε) (inv ξ),
    orderedProd_mul_orderedProd (distinct_gradings_cancel_on_steps d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine endoShift_list_prod (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (approx_unitAction_iff.1 ((u β').add_defect_approx (ξ β') (ε β'))).1
  · have hEigenCoord := fun a w => (d.sheared_gradings_cancel_of_ne h w 0).1 a
    refine (EndoShift.of_stab fun a => ?_).mono (by positivity)
    exact (((u β').stab_inv_of_cellSplit _ (hEigenCoord a)).mul ((u β').stab_inv_of_cellSplit _ (hEigenCoord a))).mul ((u β').stab_of_cellSplit _ (hEigenCoord a))

private theorem is_eigen_of_single_coord_change {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : EndoShift ((u β).U (z' β)).1 (shearedFiltration ζ j E z (finsetIndicator T) 0) (shearedFiltration ζ j E z' (finsetIndicator T) 0) (c / (p : ℝ) ^ D) := by
  have hEigenSheared : ∀ T : Finset σ, β ∉ T → EndoShift ((u β).U (z' β)).1 (shearedFiltration ζ j E z (finsetIndicator T) 0) (shearedFiltration ζ j E z' (finsetIndicator T) 0) 0 :=
    fun T hT => by
    rw [sheared_filtration_congr_on_indicator d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .of_stab fun a => (u β).stab_of_cellSplit _ fun w => d.cancelsOnSteps_of_adapted β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, sheared_filtration_indicator_insert d z (T.notMem_erase β), sheared_filtration_indicator_insert d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (approx_unitAction_iff.1 ((u β).pt (z' β))).1.box (hEigenSheared _ (T.notMem_erase β))
  · exact (hEigenSheared T hβ).mono (by positivity)

private theorem is_eigen_prod_of_nodup (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    EndoShift (l.map fun β => ((u β).U (z β)).1).prod (shearedFiltration ζ j E 0 (finsetIndicator T) 0)
      (shearedFiltration ζ j E (fun β => if β ∈ l then z β else 0) (finsetIndicator T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using EndoShift.of_stab fun a => Stab.one2 ((shearedFiltration ζ j E 0 (finsetIndicator T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := is_eigen_of_single_coord_change u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem integer_product_indicator_is_eigen (z : σ → ℤ) (T : Finset σ) :
    EndoShift (wittOperatorProduct u (WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)).1 (shearedFiltration ζ j E 0 (finsetIndicator T) 0)
      (shearedFiltration ζ j E z (finsetIndicator T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := is_eigen_prod_of_nodup u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem approximate_action_of_witt_products : WittProductActionConstruction := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := wittOperatorProduct u
            zero := witt_operator_product_zero u
            poly := has_graded_polynomial_blocks_ordered_prod (fun β => (u β).over) fun β => (u β).polyExpansion
            inv3 := has_graded_polynomial_blocks_ordered_prod (fun β ξ => ((u β).over ξ).inv2) fun β => (u β).invExpansion
            commute_sum_proj := fun ξ _ => witt_product_commutes_lower_projection u ξ
            preserves_secondCoord_cell := witt_product_fixes_lower_cell u
            add_defect_cell_shift := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ integer_product_indicator_is_eigen u hc z T a }, fun ξ => witt_operator_product_val u ξ⟩
  rw [const]
  exact (congrArg _ (d.isCoordCellDecomposition_C.cell_up_fst β a)).trans_le
    ((witt_product_add_defect_is_eigen u hc ξ ε β a).trans_eq (d.isCoordCellDecomposition_C.cell_up_fst β _).symm)

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
