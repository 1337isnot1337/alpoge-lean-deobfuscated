/- Reading edition
Characterizes leading coefficient spaces of cell decompositions, writes graded jet spaces
as suprema of intersected steps, and shows they equal the cell closure of the stable
leading space with dimension equal to growth rate.
-/

module
public import P.Auxiliary.L.LeadingSubmoduleOfFilteredWindows

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedFamily M}

theorem mem_leadingCoefficientSpace {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.leadingCoefficientSpace g z R j).toSubmodule2 ↔ ∃ x ∈ (𝔟.jets g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (intStep z (R - i + if i < j then 1 else 0)).toSubmodule2) ∧
        w - x j ∈ (intStep z (R - j + 1)).toSubmodule2 := by
  unfold SaturatedFamily.leadingCoefficientSpace
  simp only [mem_sup_toSubmodule_iff_sub, mem_map_toSubmodule, mem_inf2, mem_sigmaTensor_iff, mem_iff_apply_mem_to_submodule, coordinate_action_eq_apply, intStep, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem intStep_succ_le_leadingCoeffSpace (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    intStep z (R - j + 1) ≤ 𝔟.leadingCoefficientSpace g z R j := by
  unfold SaturatedFamily.leadingCoefficientSpace
  simp only [intStep, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem leadingCoeffSpace_le_intStep (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.leadingCoefficientSpace g z R j ≤ intStep z (R - j) := by
  refine le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := mem_leadingCoefficientSpace.1 hw
  have h := add_mem (by simpa using hx j)
      (toSubmodule_mono (intStep_antitone z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem gradedJetSpace_eq_iSup_intStep (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j)) := by
  unfold SaturatedFamily.gradedJetSpace
  congr 1
  funext j
  rw [intStep]
  congr 2
  push_cast
  ring

variable {c : CellDecomposition M}

theorem mem_jetLead {w : M.W} : w ∈ (gradedMatrixAction 𝔟 g c).toSubmodule2 ↔ ∃ x ∈ (𝔟.jets g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (intStep c.z (c.R - i)).toSubmodule2) ∧ sumGradedProjections c _ c.R x = w := by
  unfold gradedMatrixAction
  rw [mem_lead_iff (filtered_window_le_window 𝔟 (intStep c.z))]
  simp only [filteredWindow, mem_inf2, mem_coefficient_window_iff]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem cell_term_le_cellClosure_stableLead (j : Fin (2 * c.R + 1)) :
    𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j)) ≤ (swap c).cellClosure Unit (gradedMatrixAction 𝔟 g c) := by
  rw [gradedSubobject_eq_iSup]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (le_of_toSubmodule_le fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := mem_inf_toSubmodule.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := mem_leadingCoefficientSpace.1 hwc
  have affine_height_le_projection_add_const : ∀ i : Fin (2 * c.R + 1), x i ∈ (intStep c.z (c.R - i)).toSubmodule2 := fun i =>
    toSubmodule_mono (intStep_antitone c.z (by split_ifs <;> omega)) (hi i)
  have hWitness : sumGradedProjections c _ c.R x ∈ (intStep c.z' (-(c.R - j))).toSubmodule2 := by
    unfold sumGradedProjections
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (intStep c.z (c.R - i + 1)).toSubmodule2 := by simpa [hij] using hi i
      rw [mem_intStep_iff_projections_below.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact toSubmodule_mono (intStep_antitone c.z' (by omega)) (projection_mem_opposite_intStep c _ _)
  have hJetEqW : prob c (c.R - j) (sumGradedProjections c _ c.R x) = w := by
    have h := mem_intStep_iff_projections_below.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [proj_sum_graded_projections, ← h, projection_eq_self_of_mem_both (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hwc) hw']
  have hd : w - sumGradedProjections c _ c.R x ∈ (intStep c.z' (-((c.R : ℤ) - j - 1))).toSubmodule2 := by
    have h := neg_mem (sub_projection_mem_opposite_next hWitness)
    rwa [hJetEqW, neg_sub (sumGradedProjections c _ c.R x)] at h
  refine mem_inf_toSubmodule.2 ⟨mem_sup_toSubmodule_iff_sub.2 ⟨_, mem_inf_toSubmodule.2 ⟨mem_jetLead.2 ⟨x, hx, affine_height_le_projection_add_const, rfl⟩, hWitness⟩, ?_⟩, ?_⟩
  · show _ ∈ (intStep c.z' _).toSubmodule2
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (intStep c.z _).toSubmodule2
    rw [neg_neg]
    exact toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hwc

private theorem cellClosure_stableLead_le_jetSpace : (swap c).cellClosure Unit (gradedMatrixAction 𝔟 g c) ≤ 𝔟.gradedJetSpace g c := by
  rw [gradedSubobject_eq_iSup, gradedJetSpace_eq_iSup_intStep]
  refine iSup_le fun m => ?_
  show ((gradedMatrixAction 𝔟 g c ⊓ intStep c.z' m) ⊔ intStep c.z' (m + 1)) ⊓ intStep c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [intStep_eq_bot_of_lt c.boundedBy_dual hm, intStep_eq_bot_of_lt c.boundedBy_dual (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [intStep_eq_bot_of_lt c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (le_of_toSubmodule_le fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := mem_inf_toSubmodule.1 hw
  obtain ⟨v, hWitness, hwv⟩ := mem_sup_toSubmodule_iff_sub.1 hw
  obtain ⟨hMemJetLead, hMemRightSubmodule⟩ := mem_inf_toSubmodule.1 hWitness
  obtain ⟨x, hx, affine_height_le_projection_add_const, rfl⟩ := mem_jetLead.1 hMemJetLead
  have hSumGradedMem : sumGradedProjections c _ c.R x ∈ (intStep c.z' (-(c.R - j))).toSubmodule2 := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine mem_inf_toSubmodule.2 ⟨mem_leadingCoefficientSpace.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : prob c (c.R - i) (x i) = 0 := by
        rw [← proj_sum_graded_projections (c := c) (N := c.R) x i]
        exact mem_opposite_iff_projections_above.1 hSumGradedMem _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using sub_projection_mem_next_step (affine_height_le_projection_add_const i)
    · simpa using affine_height_le_projection_add_const i
  · refine mem_intStep_iff_projections_below.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [mem_intStep_iff_projections_below.1 hwz l (by omega), mem_intStep_iff_projections_below.1 (affine_height_le_projection_add_const j) l hl]
    · have h1 := mem_opposite_iff_projections_above.1 (show w - sumGradedProjections c _ c.R x ∈ (intStep c.z' (-((c.R : ℤ) - j - 1))).toSubmodule2 by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, proj_sum_graded_projections] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem hMemRightSubmodule (toSubmodule_mono (intStep_antitone c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem shift_mem_leadingCoeffSpace_of_mem (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.gradedJetSpace g c).toSubmodule2) :
    prob c (c.R - j) w ∈ (𝔟.leadingCoefficientSpace g c.z c.R j).toSubmodule2 := by
  rw [gradedJetSpace_eq_iSup_intStep] at hw
  refine toSubmodule_mono ?_ (mem_pushforward_toSubmodule.2 ⟨w, hw, gradedProjector_apply c _ w⟩)
  refine (Sub.gc_mapEnd_comapEnd _).l_le (iSup_le fun i => (Sub.gc_mapEnd_comapEnd _).le_u (le_of_toSubmodule_le fun u hu => ?_))
  obtain ⟨v, hWitness, rfl⟩ := mem_pushforward_toSubmodule.1 hu
  obtain ⟨hvc, hv'⟩ := mem_inf_toSubmodule.1 hWitness
  have hCombinedCondition := projection_eq_self_of_mem_both (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z i) hvc) hv'
  rw [gradedProjector_apply]
  by_cases hij : i = j
  · subst hij
    rwa [hCombinedCondition]
  · rw [← hCombinedCondition, projection_orthogonal c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem gradedJetSpace_eq_graded_jetLead (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c = (swap c).cellClosure Unit (gradedMatrixAction 𝔟 g c) :=
  le_antisymm (by rw [gradedJetSpace_eq_iSup_intStep]; exact iSup_le cell_term_le_cellClosure_stableLead) cellClosure_stableLead_le_jetSpace

theorem dim_gradedJetSpace (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M) : FiniteRankModel.size2 (𝔟.gradedJetSpace g c) = 𝔟.growthRate := by
  rw [gradedJetSpace_eq_graded_jetLead, CellDecomposition.dim_cellClosure, dimension_stable_lead 𝔟 hg]

theorem gradedJetSpace_cancels (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    Filtration2.IsCellSplit c.z c.z' (𝔟.gradedJetSpace g c) := by
  rw [gradedJetSpace_eq_graded_jetLead]
  exact compatibility_swap_iff.1 ((swap c).isCellSplit_cellClosure _)

theorem gradedJetSpace_slice_eq_leading (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.gradedJetSpace g c ⊓ intStep c.z (c.R - j)) ⊔ intStep c.z (c.R - j + 1) = 𝔟.leadingCoefficientSpace g c.z c.R j := by
  refine le_antisymm (sup_le (le_of_toSubmodule_le fun w hw => ?_) (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j))
      (le_of_toSubmodule_le fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := mem_inf_toSubmodule.1 hw
    have h := add_mem (shift_mem_leadingCoeffSpace_of_mem j hw) (toSubmodule_mono (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j) (sub_projection_mem_next_step hwz))
    rwa [add_sub_cancel] at h
  · have hs := sub_projection_mem_next_step (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hw)
    refine mem_sup_toSubmodule_iff_sub.2 ⟨prob c (c.R - j) w, mem_inf_toSubmodule.2 ⟨?_, projection_mem_intStep c _ w⟩, hs⟩
    rw [gradedJetSpace_eq_iSup_intStep]
    refine toSubmodule_mono (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.leadingCoefficientSpace g c.z c.R i ⊓ intStep c.z' (-(c.R - i)))
        j) (mem_inf_toSubmodule.2 ⟨?_, projection_mem_opposite_intStep c _ w⟩)
    have h := sub_mem hw (toSubmodule_mono (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end LocalModels.GradedJet
end AuxiliaryTheory
