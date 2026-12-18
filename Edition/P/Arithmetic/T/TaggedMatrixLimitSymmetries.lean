/- Reading edition
For a pair cut limit Φ, prove InFixedPolar Φ. Under WindowParams p η l and Good D
η l j G, transport Φ under any g in LinearGroup p j, prove shear box identities
for limitPair and Φ, and deduce Invariant2 (digitCoordPair p j 0 1) Φ.
-/

import P.Arithmetic.C.CutOutInWeightModel

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation.LocalConstruction
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}
variable [K : MeasurableCutSet]

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParams p η l) (hG : Good D η l j G) {u Φ : W.M.F}
omit h hG in
theorem HasPairCutLimit.inFixedPolar (hΦ : HasPairCutLimit O η' l' u Φ) : InFixedPolar Φ := by
  obtain ⟨Ξ, hXiSpec, R⟩ := exists_inputCoordOppositeData W j 2
  have p₁ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (restrictedTentWeight_admissible (p := p) η' l')
  have p₂ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  have hTargetApprox : ControlledApprox Ξ Φ (targetDegree D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.supported_on_of_depends_on (fixed_box_of_eqv (weighted_digit_sum_symmetric p₁).eqv (weighted_digit_sum_symmetric p₂).eqv g₀.uniform))).trans hΦ.target_degree_approx
  simpa using hTargetApprox.inFixedPolar R.opposite ((isBoxCone_cancels_on_steps R.opposite).box _ (R.cancels_weighted_digit_sum D p₁ two_pos) _ (R.cancels_weighted_digit_sum D p₂ one_lt_two))
    (inFixedPolar_box_of_symmetric (weighted_digit_sum_symmetric p₁) (weighted_digit_sum_symmetric p₂) g₀.uniform) R.inv 0

include h hG
theorem HasPairCutLimit.move (hΦ : HasPairCutLimit O η' l' u Φ) (g : LinearGroup p j) : rho2 _ evenEmbedding g • Φ ∈ closedLevelSet G g {0, 1} (upperThreshold η' l') ∧
    O.inducedMap (rho2 _ evenEmbedding g • Φ) = limitPair O η' l' (basisImage g 0) (basisImage g 1) ∧ (pairExpansion g 0 1).On2 (rho2 _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using closedLevelSet.move h hG hΦ.mem_closedLevelSet g, ?_, by simpa [CoordBlock.On2, pairExpansion] using hΦ.on⟩
  rw [GrowthActionCompatibility.inducedMap, ← even_coordinate_action_apply, ← O.T.transfer_equivariant, ← GrowthActionCompatibility.inducedMap, hΦ.inducedMap, limitPair, limitPair, ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 0),
    ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 1), ← O.toFiltration_F_weight h hG (restrictedTentWeight_admissible η' l') g (reduceCoeffs_basis_ne_zero 0)]
  simp only [GroupAction2.toFiltration3, FiniteRankModel.mapFiltration_add, FiniteRankModel.mapFiltration_smul]

theorem limitPair_shear_box_eq (i : ℕ) :
    limitPair O η' l' (basisVector 0 + basisVector (2 * i + 2)) (basisVector 1 + basisVector (2 * i + 3)) ⊞₂ limitPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) =
      limitPair O η' l' (basisVector 0) (basisVector 1) ⊞₂ limitPair O η' l' (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) := by
  have hψ := restrictedTentWeight_admissible (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := basisImage_shearFromBase (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have hScaledBox : ∀ {a b : LevelVector p j}, reduceCoeffs a ≠ 0 → reduceCoeffs b ≠ 0 → O.Z.isCancelledAll (upperThreshold η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.isFibreClosedCone_cancelled.cone.smul _ _ (cancelled_generator_pair O h hG ha hb)
  have ind := generator_forms_independent (shearFromBase p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have hReducedBasisIndependent : LinearIndependent (ZMod p) ![reduceCoeffs (basisVector 0 : LevelVector p j), reduceCoeffs (basisVector (2 * i + 2) : LevelVector p j)] :=
    generator_forms_independent 1 (by omega)
  have V := generator_quad_eq_graph (O := O) h hG (shearFromBase p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := generator_quad_eq_graph (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.up_properties h j.le_succ).2.1
  have e := le_prodBoxSum (symmetric_up h hG) (symmetric_up h hG) (symmetric_up h hG).eqv (symmetric_up h hG).eqv flat flat _ _
    ((generalPosition_pair zero_ne_one).pair2 (generalPosition_pair (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_pairIndexSet (by omega))).uniform
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add] at V
  rw [limitPair, limitPair, limitPair, box_interchange_of_cancelled hψ (hScaledBox (b₀ ▸ reduce_basis_image_ne_zero _ 0) (b₁ ▸ reduce_basis_image_ne_zero _ 1))
      (hScaledBox (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) ind (i := 0) (by simp [reduce_coeffs_add, reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]),
    box_interchange_of_cancelled hψ (hScaledBox (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) (hScaledBox (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) hReducedBasisIndependent (i := 0)
      (by simp [reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]), reduce_coeffs_add, O.Z.F_add_box_eq hψ hReducedBasisIndependent, ← smul_box, ← smul_box, V]
  exact congrArg₂ (fun x y => upperThreshold η' l' • x ⊞₂ y) ((congrArg O.inducedMap e).trans V'.symm) rfl

theorem HasPairCutLimit.flat (hΦ : HasPairCutLimit O η' l' u Φ) (i : ℕ) : rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ =
    Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := basisImage_shearToBase (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := basisImage_shearFromBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := basisImage_swapBaseWithPair (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : basisImage (shearToBase p j i * swapBaseWithPair p j i) 0 = basisVector 0 + basisVector (2 * i + 2) := by rw [basisImage_mul, c₀, ← a₀]
  have e₁ : basisImage (shearToBase p j i * swapBaseWithPair p j i) 1 = basisVector 1 + basisVector (2 * i + 3) := by rw [basisImage_mul, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (shearToBase p j i * swapBaseWithPair p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (swapBaseWithPair p j i)
  have hIndexPairsDisjoint : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_basisImage (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_basisImage (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hPairAtM := closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_basisImage (g' := 1) c₀ c₁) m₂
  have sp : SubFamily (shearFromBase p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = SubFamily 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => basisImage_mem_subFamily (1 : LinearGroup p j) hl
    have hUnionIndex := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => basisImage_mem_subFamily (shearFromBase p j i) hl
    refine subFamily_eq_of_mutual_mem ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one hUnionIndex ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at hUnionIndex
      exact ⟨⟨(Submodule.add_mem_iff_left _ hUnionIndex.2.1).1 hUnionIndex.1.1,
        (Submodule.add_mem_iff_left _ hUnionIndex.2.2).1 hUnionIndex.1.2⟩, hUnionIndex.2⟩
  rw [← dist_eq_zero, ← (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure (closedLevelSet.toFamily2 h hG sp (closedLevelSet.box h hG hIndexPairsDisjoint m₃ m₄)))
      (closedLevelSet.mem_growth_matching_closure (closedLevelSet.box h hG hIndexPairsDisjoint hΦ.mem_closedLevelSet hPairAtM))).1, (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure m₃) (closedLevelSet.mem_growth_matching_closure m₄)).2.1,
    (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.mem_closedLevelSet) (closedLevelSet.mem_growth_matching_closure hPairAtM)).2.1, dist_eq_zero]
  change O.inducedMap _ ⊞₂ O.inducedMap _ = O.inducedMap _ ⊞₂ O.inducedMap _
  rw [g₁, g₂, hΦ.inducedMap, e₀, e₁, c₀, c₁, limitPair_shear_box_eq h hG]

theorem HasPairCutLimit.invariant_digitCoordPair (hΦ : HasPairCutLimit O η' l' u Φ) : Invariant2 (digitCoordPair p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hDisjointPair⟩ := exists_disjoint_pairIndexSet (p := p) (j := j) I
  replace hDisjointPair := hDisjointPair i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := basisImage_shearToBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := basisImage_swapBaseWithPair (p := p) (j := j) i
  have hAdjacentPair := generalPosition_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : SampleDomain → Γ}, rename2 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.rename_eq_of_disjoint hI hDisjointPair.symm hAdjacentPair.dependsOn)
  have hSwapAgreeOff := pairExpansion_agree_off (g := swapBaseWithPair p j i) (by omega) c₂ c₃ c₄
  have cov' := pairExpansion_agree_off (g := shearToBase p j i * swapBaseWithPair p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [basisImage_mul, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [basisImage_mul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [basisImage_mul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := pairExpansion_is (swapBaseWithPair p j i) zero_ne_one
  have is' := pairExpansion_is (shearToBase p j i * swapBaseWithPair p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [basisImage_mul, basisImage_mul, c₀, c₁, ← basisImage, ← basisImage, a₀, a₁, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add] at is'
  have on : SupportedOn (pairIndexSet p j (2 * i + 2) (2 * i + 3)) (rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ) :=
    copySupport_on_iff.1 ((CoordBlock.on_iff_of_relations_eq (is.symm.trans hAdjacentPair.is) hSwapAgreeOff _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ = rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ :=
    smul_eq_of_on (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ agreeOff_rename hI hDisjointPair (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box2] at e
  rw [fixed, on γ I hI hDisjointPair, hΦ.flat h hG i] at e
  have off := hΦ.on.stepsDisjointGenerated (W := W) (disjoint_pairIndexSet (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_box_and_assoc_of_adapted (hΦ.inFixedPolar.g _) (copySupport_on_iff.2 on) (copySupport_adapted_iff.2 (off.g hI hDisjointPair)) (copySupport_adapted_iff.2 off)).1,
    box_comm, ← e, box_comm, dist_self]

end ArithmeticCore.E.PreliminaryApproximation.LocalConstruction
