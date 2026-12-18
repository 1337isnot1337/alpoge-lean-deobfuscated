/- Reading edition
Proves that tagged matrix limits are polar, move correctly under even embeddings into
prescribed growth sets, satisfy a flatness identity under shears, and are fixed by the
relevant coordinate stabilizer.
-/

module

public import P.CoordinateModels.L.LimitPairAndTaggedMatrixLimitPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W}
  {G : LevelFunction W j}

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParameterBounds p η l) (hG : Good D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem HasTaggedMatrixLimit.outputNode (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : InFixedPolar Φ := by
  obtain ⟨Ξ, hXi, R⟩ := exists_pairing_box_lower_bound W j 2
  have a := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (energy_admissible (p := p) η' l')
  have b := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
  have two := generalPosition_pair (p := p) (j := j) zero_ne_one
  have controlled_approx_of_same_point : ControlledApprox Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.supported_on_of_depends_on (fixed_box_of_eqv (weighted_digit_sum_symmetric a).eqv (weighted_digit_sum_symmetric b).eqv two.exists_uniform_multiplier_of_lifts))).trans hΦ.controlled_approx_of_same_point
  simpa using controlled_approx_of_same_point.outputNode R.of_equiv2 ((flat_cancels_on_steps R.of_equiv2).box _ (R.cancels_weighted_digit_sum D a two_pos) _
    (R.cancels_weighted_digit_sum D b one_lt_two)) (inFixedPolar_box_of_symmetric (weighted_digit_sum_symmetric a) (weighted_digit_sum_symmetric b) two.exists_uniform_multiplier_of_lifts) R.inv 0
private theorem survives_shear_mul_swap_base (i : ℕ) : survives (shearToBase p j i * swapBaseWithPair p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧
    survives (shearToBase p j i * swapBaseWithPair p j i) 1 = basisVector 1 + basisVector (2 * i + 3) := by
  rw [survives_mul, survives_mul, (survives_swapBaseWithPair i).1, (survives_swapBaseWithPair i).2.1]
  exact ⟨(survives_shearToBase i).1, (survives_shearToBase i).2.1⟩
include h hG
theorem HasTaggedMatrixLimit.move (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (g : LinearGroup p j) :
    rho2 _ evenEmbedding g • Φ ∈ closedLevelSet G g {0, 1} (upperThreshold η' l') ∧
    O.inducedMap (rho2 _ evenEmbedding g • Φ) = limitPair O η' l' (survives g 0) (survives g 1) ∧
      (pairExpansion g 0 1).On2 (rho2 _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using closedLevelSet.move h hG hΦ.hRouteSlots g, ?_, by simpa [SignedDigitExpansion.On2, pairExpansion] using hΦ.on⟩
  rw [GrowthActionCompatibility.inducedMap, ← even_coordinate_action_apply, ← O.T.transfer_equivariant, ← GrowthActionCompatibility.inducedMap, hΦ.inducedMap, limitPair, limitPair,
    ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 0), ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 1),
    ← O.act_filtration_step h hG (energy_admissible η' l') g (reduceCoeffs_basis_ne_zero 0)]
  simp only [GroupAction2.toFiltration3, FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_smul]
theorem limitPair_shear_box_eq (i : ℕ) :
    limitPair O η' l' (basisVector 0 + basisVector (2 * i + 2)) (basisVector 1 + basisVector (2 * i + 3)) ⊞₂
            limitPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) =
      limitPair O η' l' (basisVector 0) (basisVector 1) ⊞₂ limitPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) := by
  have hψ := energy_admissible (p := p) η' l'
  have hNonzeroPair : ∀ {a b : LevelVector p j}, reduceCoeffs a ≠ 0 → reduceCoeffs b ≠ 0 →
      O.Z.isCancelledAll (upperThreshold η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.isFibreClosedCone_cancelled.cone.smul _ _ (cancelled_generator_pair O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := survives_shearFromBase (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduceCoeffs (basisVector 0 : LevelVector p j), reduceCoeffs (basisVector (2 * i + 2) : LevelVector p j)] := generator_forms_independent 1 (by omega)
  have hIndexComparison := generator_forms_independent (shearFromBase p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := generator_quad_eq_graph (O := O) h hG (shearFromBase p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at hIndexComparison
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), evenLinearForm, evenLinearForm, linear_form_add,
    linear_form_add] at sh
  rw [limitPair, limitPair, limitPair, box_interchange_of_cancelled hψ (hNonzeroPair (b₀ ▸ reduce_basis_image_ne_zero _ 0) (b₁ ▸ reduce_basis_image_ne_zero _ 1))
      (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) hIndexComparison (i := 0) (by simp [reduce_coeffs_add, reduce_coeffs_basis])
      (by simp [reduce_coeffs_basis]),
    box_interchange_of_cancelled hψ (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _))
      base (i := 0) (by simp [reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]), reduce_coeffs_add, O.Z.F_add_box_eq hψ base,
    ← smul_box, ← smul_box, sh]
  have up := (hG.up_properties h j.le_succ).2.1
  have e := le_vectorTimesRow (symmetric_up h hG) (symmetric_up h hG) (symmetric_up h hG).eqv (symmetric_up h hG).eqv up up _ _
    ((generalPosition_pair zero_ne_one).pair2 (generalPosition_pair (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (disjoint_pairIndexSet (by omega))).exists_uniform_multiplier_of_lifts
  congr 2
  exact (congrArg O.inducedMap e).trans (generator_quad_eq_graph h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem HasTaggedMatrixLimit.flat (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (i : ℕ) :
    rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ =
      Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := survives_shearFromBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := survives_shear_mul_swap_base (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (shearToBase p j i * swapBaseWithPair p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (swapBaseWithPair p j i)
  have pB := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_survives (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have hMovedPair := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_survives (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_survives (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : SubFamily (shearFromBase p j i) s = SubFamily 1 s := by
    refine subFamily_eq_of_mutual_mem (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (survives_mem_subFamily 1 z₀) (survives_mem_subFamily 1 w₀)
    · rw [b₁]; exact add_mem (survives_mem_subFamily 1 z₁) (survives_mem_subFamily 1 w₁)
    · rw [B₂]; exact survives_mem_subFamily 1 w₀
    · rw [B₃]; exact survives_mem_subFamily 1 w₁
    · have m := sub_mem (survives_mem_subFamily (shearFromBase p j i) z₀) (survives_mem_subFamily _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (survives_mem_subFamily (shearFromBase p j i) z₁) (survives_mem_subFamily _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ survives_mem_subFamily (shearFromBase p j i) w₀ :)
    · exact (B₃ ▸ survives_mem_subFamily (shearFromBase p j i) w₁ :)
  have L := closedLevelSet.mem_growth_matching_closure (closedLevelSet.toFamily2 h hG sp (closedLevelSet.box h hG (by simp) pB hMovedPair))
  rw [← dist_eq_zero, ← (map_preserves_cone_geometry h hG O.T L (closedLevelSet.mem_growth_matching_closure (closedLevelSet.box h hG (by simp) hΦ.hRouteSlots n₁))).1,
    (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure pB) (closedLevelSet.mem_growth_matching_closure hMovedPair)).2.1,
    (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (closedLevelSet.mem_growth_matching_closure n₁)).2.1, dist_eq_zero]
  change O.inducedMap _ ⊞₂ O.inducedMap _ = O.inducedMap _ ⊞₂ O.inducedMap _
  rw [g₁, g₂, hΦ.inducedMap, f₀, f₁, c₀, c₁, limitPair_shear_box_eq h hG]
theorem HasTaggedMatrixLimit.perm_apply_eq_of_fixes_torsion (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Invariant2 (digitCoordPair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hForallGeIndex⟩ := exists_doubling_element (p := p) (j := j) I
  have hAtIndex := hForallGeIndex i le_rfl
  obtain ⟨-, -, a₂⟩ := survives_shearToBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := survives_shear_mul_swap_base (p := p) (j := j) i
  have hAdjacentPair := generalPosition_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : SampleDomain → Γ}, rename2 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have hKeepGamma := keep hγ
  have hKeepRenaming := keep (Renaming.rename_eq_of_disjoint hI hAtIndex.symm hAdjacentPair.dependsOn)
  have hSwapDistinct := pairExpansion_is (swapBaseWithPair p j i) zero_ne_one
  rw [c₀, c₁] at hSwapDistinct
  have hSwappedPhi : SupportedOn (pairIndexSet p j (2 * i + 2) (2 * i + 3)) (rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ) :=
    copySupport_on_iff.1 ((SignedDigitExpansion.on_iff_of_relations_eq (hSwapDistinct.symm.trans hAdjacentPair.is) (pairExpansion_agree_off (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have hCompositeDistinct := pairExpansion_is (shearToBase p j i * swapBaseWithPair p j i) zero_ne_one
  rw [f₀, f₁, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add] at hCompositeDistinct
  have hCompositeAtPair := pairExpansion_agree_off (g := shearToBase p j i * swapBaseWithPair p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [survives_mul, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [survives_mul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [survives_mul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have hMoveAux := smul_eq_of_on (hΦ.move h hG _).2.2 (fun ω => hCompositeDistinct ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (hKeepGamma ω)) (congrArg Prod.fst (hKeepRenaming ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (hKeepGamma ω)) (congrArg Prod.snd (hKeepRenaming ω))))
    fun a b e => hCompositeAtPair ▸ agreeOff_rename hI hAtIndex (hCompositeAtPair ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box2] at e
  rw [hMoveAux, hSwappedPhi γ I hI hAtIndex, hΦ.flat h hG i] at e
  have off := hΦ.on.agreeOff (W := W) (disjoint_pairIndexSet (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (dist_box_and_assoc_of_adapted (hΦ.outputNode.g _) (copySupport_on_iff.2 hSwappedPhi) (copySupport_adapted_iff.2 (off.g hI hAtIndex))
    (copySupport_adapted_iff.2 off)).1
  rw [box_comm _ (γ • Φ), box_comm _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
