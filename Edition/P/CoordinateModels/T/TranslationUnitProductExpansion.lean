/- Reading edition
Builds the product over coordinates of expansion units for each sheared filtration, proves
stabilization, commutation and eigen properties, and deduces bounded expansion data exist
for all large D when p is odd.
-/

module

public import P.CoordinateModels.G.GaussianLawOfShearedFiltration
public import P.CoordinateModels.F.FloorBoxGradingOnIntervalQuotients
public import P.CoordinateModels.W.WittOperatorExpansionExistencePart2
import P.CoordinateModels.A.ArithmeticCompatibleFormsMonoid
import P.CoordinateModels.G.GeometricCellProjectionsPart2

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
private theorem indicator_insert {β : σ} {T : Finset σ} (h : β ∉ T) :
    ratIndicator (insert β T) = Pi.single β 1 + ratIndicator T := by
  funext x
  by_cases e : x = β <;> simp [ratIndicator, e, h]
namespace GaussianFiltrationData
variable (d : GaussianFiltrationData ζ κ j E)

private theorem indicator_filtration_insert (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    shearedFiltration ζ j E z (ratIndicator (insert β T)) 0 = (d.shearedGrading β (z β)).up ⊞₂ shearedFiltration ζ j E z (ratIndicator T) 0 := by
  rw [indicator_insert h, ← d.shearedFiltration_single_left z β, ← d.shearedFiltration_add, add_zero]
include d in
private theorem indicator_filtration_congr {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    shearedFiltration ζ j E z (ratIndicator T) 0 = shearedFiltration ζ j E z' (ratIndicator T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.perm_apply_eq_of_fixes_torsion z, d.perm_apply_eq_of_fixes_torsion z'] <;> intro <;> simp [ratIndicator]
  | @insert β T hβ ih =>
    rw [d.indicator_filtration_insert z hβ, d.indicator_filtration_insert z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem sheared_grading_cancels_of_ne (β β' : σ) (h : β ≠ β') (w w') :
    (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').up ∧ (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').down2 :=
  d.sheared_gradings_cancel_of_ne h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c)

private def translationUnitProd (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : (Compatibility W.M)ˣ :=
  orderedUnitProd d.sheared_grading_cancels_of_ne (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem translationUnitProd_val (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) :
    (translationUnitProd u ξ).1 = orderedProd fun β => ((u β).U (ξ β)).1 := rfl
private theorem translationUnitProd_inv_val (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) :
    (translationUnitProd u ξ)⁻¹.1 = orderedProd fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem translationUnitProd_zero : translationUnitProd u 0 = 1 :=
  Units.ext (by simp [translationUnitProd_val, WittOperatorExpansion.U_zero, orderedProd_one])
private theorem orderedProd_weighted_coeff_bound {f : σ → WittVector p (PrimeFieldClosure2 p) → Compatibility W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → Compatibility W.M}
    (hf : ∀ β ξ, Over (d.shearedGrading β) (f β ξ)) (inducedMap : ∀ β, weightedCoeffBound (d.shearedGrading β 0) D (f β) (co β)) :
    d.interp.HasGradedPolynomialBlocks D fun ξ => orderedProd fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := list_prod_mem_forms_sum
    (fun β => (inducedMap β).block_mem_single_slot_forms (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have hOver8 : ∀ β (i : ℤ), Over (d.shearedGrading β) ((d.shearedGrading β 0).prob p D i) := fun _ _ => Over.subst_computed_inputs 0 _
  have el := d.interp.weight_cell_proj_of_coord_steps d.roundedOppositePair_C.cell_up_fst d.roundedOppositePair_C.cell_down_fst D
  rw [el, el,
    orderedProd_mul_orderedProd d.sheared_grading_cancels_of_ne (fun β => hOver8 β (k' β)) (fun β => hf β (ξ β)),
    orderedProd_mul_orderedProd d.sheared_grading_cancels_of_ne (fun β => (hOver8 β (k' β)).mul (hf β (ξ β))) (fun β => hOver8 β (k β))]
  exact hF ξ
private theorem translationUnitProd_stab {S : W.M.Sub Unit} (h : ∀ β w, (d.shearedGrading β w).IsCellSplit S)
    (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) : Stab (translationUnitProd u ξ).1 S :=
  stab_list_prod (fun β => (u β).stab_of_cellSplit (ξ β) (h β)) _
private theorem translationUnitProd_commute_sum_proj (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (translationUnitProd u ξ).1 (d.interp.e (lowerUnit ⁻¹' F)) :=
  d.interp.commute_cell_proj_of_stab (measurable_coordSum hF) (translationUnitProd_stab u (fun β w => d.sheared_split_coord_sum_cell β w hF) ξ)
    (translationUnitProd_stab u (fun β w => d.sheared_split_coord_sum_cell β w hF.compl) ξ)
private theorem translationUnitProd_map_second_cell (ξ : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).mapEnd (translationUnitProd u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.shearedGrading β' w).CancelsOnSteps (d.secondGrading β).up := fun β' w =>
    d.shearedFiltration_single_right 0 β ▸ d.cancelsOnSteps_of_adapted β' w 0 (s := 0) rfl
  rw [d.roundedOppositePair_C.cell_up_snd]
  exact congrArg (·.step a) (smul_eq_self_of_stab (u := translationUnitProd u ξ) (x := (d.secondGrading β).up) fun a' =>
    translationUnitProd_stab u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem translationUnitProd_defect_isEigen (ξ ε : CoordinateModels.WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) :
    IsEigen ((translationUnitProd u ε)⁻¹ * (translationUnitProd u ξ)⁻¹ * translationUnitProd u (ξ + ε)).1 (d.shearedGrading β 0).up (d.shearedGrading β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have hOver8 := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, translationUnitProd_inv_val, translationUnitProd_inv_val, translationUnitProd_val,
    orderedProd_mul_orderedProd d.sheared_grading_cancels_of_ne (fun β => (hOver8 β _).inv2) (fun β => (hOver8 β _).inv2),
    orderedProd_mul_orderedProd d.sheared_grading_cancels_of_ne (fun β => ((hOver8 β _).inv2).mul (hOver8 β _).inv2) (fun β => hOver8 β _)]
  refine (isEigen_list_prod (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (approx_unitAction_iff.1 ((u β').valBound2 (ξ β') (ε β'))).1
  refine (IsEigen.of_stab fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').diagonal_equalizer_stable _ fun z => (d.sheared_grading_cancels_of_ne β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem single_translation_indicator_isEigen {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    IsEigen ((u β).U (z' β)).1 (shearedFiltration ζ j E z (ratIndicator T) 0) (shearedFiltration ζ j E z' (ratIndicator T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => IsEigen.of_stab fun a =>
    (u β).stab_of_cellSplit (z' β) fun w => d.cancelsOnSteps_of_adapted β w z (s := ratIndicator T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.indicator_filtration_insert z (Finset.notMem_erase β T),
      d.indicator_filtration_insert z' (Finset.notMem_erase β T),
      indicator_filtration_congr d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((approx_unitAction_iff.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← indicator_filtration_congr d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem list_translation_indicator_isEigen (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    IsEigen (l.map fun β => ((u β).U (z β)).1).prod (shearedFiltration ζ j E 0 (ratIndicator T) 0)
      (shearedFiltration ζ j E (fun β => if β ∈ l then z β else 0) (ratIndicator T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using IsEigen.of_stab fun a => Stab.one2 ((shearedFiltration ζ j E 0 (ratIndicator T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (single_translation_indicator_isEigen u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem integer_translation_isEigen (z : σ → ℤ) (T : Finset σ) :
    IsEigen (translationUnitProd u (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)).1 (shearedFiltration ζ j E 0 (ratIndicator T) 0)
      (shearedFiltration ζ j E z (ratIndicator T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := list_translation_indicator_isEigen u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end GaussianFiltrationData

theorem GaussianFiltrationData.exists_eventual_translation_data (d : GaussianFiltrationData ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (ApproximateWittAction d.interp D c) := by
  choose c hc using fun β => exists_eventually_mapped_witt_witness hp (d.b.X β) (d.b.size2 β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : WittOperatorExpansion (d.shearedGrading β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := GaussianFiltrationData.translationUnitProd u
    zero := GaussianFiltrationData.translationUnitProd_zero u
    poly := GaussianFiltrationData.orderedProd_weighted_coeff_bound (fun β => (u β).over)
      fun β => (u β).blockOfSubmodules
    inv3 := GaussianFiltrationData.orderedProd_weighted_coeff_bound (fun β ξ => ((u β).over ξ).inv2) fun β => (u β).hInvCoeffBound
    over2 := fun ξ _ hF => GaussianFiltrationData.translationUnitProd_commute_sum_proj u ξ hF
    compat4 := GaussianFiltrationData.translationUnitProd_map_second_cell u
    valBound2 := fun ξ ε β a => by
      rw [show d.interp.C = d.C from rfl, d.roundedOppositePair_C.cell_up_fst, d.roundedOppositePair_C.cell_up_fst]
      exact (GaussianFiltrationData.translationUnitProd_defect_isEigen u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (GaussianFiltrationData.integer_translation_isEigen u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
