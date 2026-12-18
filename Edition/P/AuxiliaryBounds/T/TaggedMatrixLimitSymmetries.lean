/- Reading edition
Shows that a tagged matrix limit satisfies polarity, is moved by generators to prescribed
limit pairs, satisfies a flatness identity under shear and swap elements, and is fixed by
a stabilizer.
-/

module

public import P.AuxiliaryBounds.T.TaggedLimitForPairedLift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
open _root_.AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportData W}
  {G : DigitFamily W j}

variable [W.IsDense] {O : GrowthLiftData D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem HasTaggedMatrixLimit.outputNode (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : InFixedPolar Φ := by
  obtain ⟨Ξ, hXi, R⟩ := exists_shearReductionData W j 2
  have a := is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (is_admissible_weight_energy (p := p) η' l')
  have b := is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
  have two := generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one
  have controlled_approx_of_same_point : ControlledApprox Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.supported_on_of_depends_on (fixedByStabilizer_pair_box (equivariant_polar_weighted_digit_sum a).eqv (equivariant_polar_weighted_digit_sum b).eqv two.exists_uniform_multiplier_of_lifts))).trans hΦ.controlled_approx_of_same_point
  simpa using controlled_approx_of_same_point.outputNode R.of_equiv2 ((flat_cancels_on_steps R.of_equiv2).box _ (R.cancelsOnSteps_digitWeightedSum D a two_pos) _
    (R.cancelsOnSteps_digitWeightedSum D b one_lt_two)) (inFixedPolar_box_equivariant (equivariant_polar_weighted_digit_sum a) (equivariant_polar_weighted_digit_sum b) two.exists_uniform_multiplier_of_lifts) R.inv 0
private theorem shear_mul_swap_base_vectors (i : ℕ) : basisImage (pairShear p j i * swapBasePair p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧
    basisImage (pairShear p j i * swapBasePair p j i) 1 = basisVector 1 + basisVector (2 * i + 3) := by
  rw [survives_mul, survives_mul, (survives_swapBaseWithPair i).1, (survives_swapBaseWithPair i).2.1]
  exact ⟨(survives_shear_to_base i).1, (survives_shear_to_base i).2.1⟩
include h hG
theorem HasTaggedMatrixLimit.move (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (g : LinearGroup p j) :
    rho2 _ evenEmbedding g • Φ ∈ constantWeightGrowthClosure G g {0, 1} (upperThreshold η' l') ∧
    O.inducedMap (rho2 _ evenEmbedding g • Φ) = taggedPair O η' l' (basisImage g 0) (basisImage g 1) ∧
      (pairExpansion g 0 1).On2 (rho2 _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using constantWeightGrowthClosure.move h hG hΦ.hClosure21 g, ?_, by simpa [SignedDigitExpansion.On2, pairExpansion] using hΦ.on⟩
  rw [GrowthLiftData.inducedMap, ← even_action_to_filtration, ← O.T.transfer_equivariant, ← GrowthLiftData.inducedMap, hΦ.inducedMap, taggedPair, taggedPair,
    ← toFiltration_growthGenerator h hG g (reduceCoeffs_basis_ne_zero 0), ← toFiltration_growthGenerator h hG g (reduceCoeffs_basis_ne_zero 1),
    ← O.act_filtration_step h hG (is_admissible_weight_energy η' l') g (reduceCoeffs_basis_ne_zero 0)]
  simp only [GroupAction2.toFiltration3, FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_smul]
theorem tagged_pair_box_shear_invariant (i : ℕ) :
    taggedPair O η' l' (basisVector 0 + basisVector (2 * i + 2)) (basisVector 1 + basisVector (2 * i + 3)) ⊞₂
            taggedPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) =
      taggedPair O η' l' (basisVector 0) (basisVector 1) ⊞₂ taggedPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) := by
  have hψ := is_admissible_weight_energy (p := p) η' l'
  have hNonzeroPair : ∀ {a b : PrimePowerCoordSpace p j}, reduceCoeffs a ≠ 0 → reduceCoeffs b ≠ 0 →
      O.Z.isCancelledAll (upperThreshold η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.isFibreClosedCone_cancelled.cone.smul _ _ (cancelled_growthGenerator_pair O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := survives_shear_from_base (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduceCoeffs (basisVector 0 : PrimePowerCoordSpace p j), reduceCoeffs (basisVector (2 * i + 2) : PrimePowerCoordSpace p j)] := independent_survives 1 (by omega)
  have hIndexComparison := independent_survives (shearFromBase p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := growthGenerator_box_four_eq_graph (O := O) h hG (shearFromBase p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at hIndexComparison
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), evenForm, evenForm, linear_form_add,
    linear_form_add] at sh
  rw [taggedPair, taggedPair, taggedPair, box_interchange_of_independent_pair hψ (hNonzeroPair (b₀ ▸ reduce_coeffs_survives_ne_zero _ 0) (b₁ ▸ reduce_coeffs_survives_ne_zero _ 1))
      (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) hIndexComparison (i := 0) (by simp [reduce_coeffs_add, reduce_coeffs_basis])
      (by simp [reduce_coeffs_basis]),
    box_interchange_of_independent_pair hψ (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) (hNonzeroPair (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _))
      base (i := 0) (by simp [reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]), reduce_coeffs_add, O.Z.F_add_box_eq hψ base,
    ← smul_box, ← smul_box, sh]
  have up := (hG.up_properties_of_le h j.le_succ).2.1
  have e := vectorTimesRow_mono (equivariantPolarFamily_up h hG) (equivariantPolarFamily_up h hG) (equivariantPolarFamily_up h hG).eqv (equivariantPolarFamily_up h hG).eqv up up _ _
    ((generalPosition_pair_evenBasisForm zero_ne_one).pair2 (generalPosition_pair_evenBasisForm (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (disjoint_pairDigitIndices (by omega))).exists_uniform_multiplier_of_lifts
  congr 2
  exact (congrArg O.inducedMap e).trans (growthGenerator_box_four_eq_graph h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem HasTaggedMatrixLimit.flat (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (i : ℕ) :
    rho2 _ evenEmbedding (pairShear p j i * swapBasePair p j i) • Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j i) • Φ =
      Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := survives_shear_from_base (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := shear_mul_swap_base_vectors (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (pairShear p j i * swapBasePair p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (swapBasePair p j i)
  have pB := constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have hMovedPair := constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (g' := 1) c₀ c₁) m₂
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
  have L := constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.toFamily2 h hG sp (constantWeightGrowthClosure.box h hG (by simp) pB hMovedPair))
  rw [← dist_eq_zero, ← (to_filtration_dist_add_gram h hG O.T L (constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.box h hG (by simp) hΦ.hClosure21 n₁))).1,
    (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure pB) (constantWeightGrowthClosure.mem_growth_matching_closure hMovedPair)).2.1,
    (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) (constantWeightGrowthClosure.mem_growth_matching_closure n₁)).2.1, dist_eq_zero]
  change O.inducedMap _ ⊞₂ O.inducedMap _ = O.inducedMap _ ⊞₂ O.inducedMap _
  rw [g₁, g₂, hΦ.inducedMap, f₀, f₁, c₀, c₁, tagged_pair_box_shear_invariant h hG]
theorem HasTaggedMatrixLimit.perm_apply_eq_of_fixes_torsion (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Invariant2 (evenBasisPair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hForallGeIndex⟩ := exists_doubling_element (p := p) (j := j) I
  have hAtIndex := hForallGeIndex i le_rfl
  obtain ⟨-, -, a₂⟩ := survives_shear_to_base (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := shear_mul_swap_base_vectors (p := p) (j := j) i
  have hAdjacentPair := generalPosition_pair_evenBasisForm (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : SampleDomain → Γ}, rename2 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have hKeepGamma := keep hγ
  have hKeepRenaming := keep (Renaming.rename_eq_of_disjoint hI hAtIndex.symm hAdjacentPair.dependsOn)
  have hSwapDistinct := pair_expansion_is_pair (swapBasePair p j i) zero_ne_one
  rw [c₀, c₁] at hSwapDistinct
  have hSwappedPhi : SupportedOn (pairDigitIndices p j (2 * i + 2) (2 * i + 3)) (rho2 _ evenEmbedding (swapBasePair p j i) • Φ) :=
    copySupport_on_iff.1 ((SignedDigitExpansion.on_iff_of_relations_eq (hSwapDistinct.symm.trans hAdjacentPair.is) (pair_expansion_agree_off_of_base_images (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have hCompositeDistinct := pair_expansion_is_pair (pairShear p j i * swapBasePair p j i) zero_ne_one
  rw [f₀, f₁, evenForm, evenForm, linear_form_add, linear_form_add] at hCompositeDistinct
  have hCompositeAtPair := pair_expansion_agree_off_of_base_images (g := pairShear p j i * swapBasePair p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [survives_mul, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [survives_mul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [survives_mul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have hMoveAux := smul_eq_of_on (hΦ.move h hG _).2.2 (fun ω => hCompositeDistinct ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (hKeepGamma ω)) (congrArg Prod.fst (hKeepRenaming ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (hKeepGamma ω)) (congrArg Prod.snd (hKeepRenaming ω))))
    fun a b e => hCompositeAtPair ▸ agreeOff_renaming_of_disjoint hI hAtIndex (hCompositeAtPair ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box2] at e
  rw [hMoveAux, hSwappedPhi γ I hI hAtIndex, hΦ.flat h hG i] at e
  have off := hΦ.on.agreeOff (W := W) (disjoint_pairDigitIndices (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (dist_box_and_assoc_of_adapted (hΦ.outputNode.g _) (copySupport_on_iff.2 hSwappedPhi) (copySupport_adapted_iff.2 (off.g hI hAtIndex))
    (copySupport_adapted_iff.2 off)).1
  rw [box_comm _ (γ • Φ), box_comm _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
