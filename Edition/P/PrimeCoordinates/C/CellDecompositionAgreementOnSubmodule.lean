/- Reading edition
Defines when two cell decompositions agree on a fixed submodule, shows the relation is
symmetric and stable under scaling, and proves that agreeing decompositions give equal
graded jet spaces and jet maps.
-/

module

public import P.PrimeCoordinates.R.RoundedCellConstruction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {A B : M.Sub Unit}

structure CellAgreement (A : M.Sub Unit) (c c' : LocalModels.CellDecomposition M) : Prop where
  eval_pairing_cancels : Filtration2.IsCellSplit c.z c.z' A
  stepAgree : Filtration2.IsCellSplit c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace CellAgreement
variable {c c' : LocalModels.CellDecomposition M} (h : CellAgreement A c c')
include h
theorem symm : CellAgreement A c' c := ⟨h.stepAgree, h.eval_pairing_cancels, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : CellAgreement A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.eval_pairing_cancels.smul _, h.stepAgree.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [LocalModels.CellDecomposition.smul, Filtration2.smul_step_of_ne_zero hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedFamily M} (hFamily14 : 𝔟 ≤ .const A)
include hg hFamily14
private theorem leading_coefficient_space_inf_eq {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.leadingCoefficientSpace g c.z R j ⊓ A = 𝔟.leadingCoefficientSpace g c'.z R j ⊓ A := by
  have hGRadiusBound : 𝔟.jets g (2 * R + 1) ≤ productSub fun _ => A :=
    (SaturatedFamily.jets_mono hFamily14 g _).trans (SaturatedFamily.jet_const A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.jets g (2 * R + 1) ⊓ productSub Z).map (coord2 K (2 * R + 1) j) ≤ A := fun Z => by
    refine SubmoduleModel.Sub.map_le_iff_le_comap2.2 (inf_le_left.trans (hGRadiusBound.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [coord2]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold SaturatedFamily.leadingCoefficientSpace; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 hGRadiusBound, inf_assoc, inf_assoc, sigmaTensor_inf, sigmaTensor_inf]
  simp only [inf_comm A, h.z]

private theorem gradedJet_le_of_R_eq (hR : c.R = c'.R) : 𝔟.gradedJetSpace g c ≤ 𝔟.gradedJetSpace g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((SaturatedFamily.gradedJetSpace_mono c hFamily14).trans_eq
    ((SaturatedFamily.gradedJetSpace_const hg c A).trans (c.cellClosure_of_isCellSplit h.eval_pairing_cancels)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.leading_coefficient_space_inf_eq hg hFamily14 (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem gradedJet_eq : 𝔟.gradedJetSpace g c = 𝔟.gradedJetSpace g c' := by
  let c₁ : LocalModels.CellDecomposition M := ⟨c.z, c.z', max c.R c'.R, c.of_equiv2, c.int.mono (le_max_left _ _)⟩
  let c₂ : LocalModels.CellDecomposition M := ⟨c'.z, c'.z', max c.R c'.R, c'.of_equiv2, c'.int.mono (le_max_right _ _)⟩
  have h₁ : CellAgreement A c₁ c₂ := ⟨h.eval_pairing_cancels, h.stepAgree, h.z, h.z'⟩
  rw [← SaturatedFamily.gradedJetSpace_translate hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← SaturatedFamily.gradedJetSpace_translate hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.gradedJet_le_of_R_eq hg hFamily14 rfl) (h₁.symm.gradedJet_le_of_R_eq hg hFamily14 rfl)

end CellAgreement

private theorem det_chartMatrix_ne_zero (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by simp [det_chartMatrix]

variable [Infinite K] {Λ : FrobeniusData K} (j : ℕ) (s : OnePoint K)

private theorem exists_gen_approx2 (x : ApproximableFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ValuedLattice.dist2 x (ApproximableFamily.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, hFamily14, controlled_approx_of_same_point⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, ApproximableFamily.gen Λ (f + n) 𝔞 ha = ApproximableFamily.gen Λ f 𝔟 hFamily14 := fun n =>
    n.rec ⟨𝔟, hFamily14, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (ApproximableFamily.gen_succ_pull (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (ApproximableFamily.dist_le_iff_forall _ _ _).2 controlled_approx_of_same_point⟩

private theorem constantLift_eq_gen (A : M.Sub Unit) (f : ℕ) : ApproximableFamily.constantLift Λ A = ApproximableFamily.gen Λ f (.const A)
    (SaturatedFamily.const_finiteDegree_and_degree_zero A).1 := ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 A _).symm

private theorem approxMap_constLift {c : LocalModels.CellDecomposition M} (h : Filtration2.IsCellSplit c.z c.z' A) :
    ApproximableFamily.gradedJetMap j s c (ApproximableFamily.constantLift Λ A) = A := by
  rw [constantLift_eq_gen A j]
  exact (ApproximableFamily.gradedJetMap_gen j s c 0 _ _).trans
    ((SaturatedFamily.gradedJetSpace_const (det_chartMatrix_ne_zero _) _ A).trans ((c.smul _).cellClosure_of_isCellSplit (h.smul _)))

theorem CellAgreement.gradedJetMap {c c' : LocalModels.CellDecomposition M} (h : CellAgreement A c c') {y : ApproximableFamily Λ M} (hy : y ≤ ApproximableFamily.constantLift Λ A) :
    ApproximableFamily.gradedJetMap j s c y = ApproximableFamily.gradedJetMap j s c' y := by
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (ValuedLattice.valDist_nonneg ..))
  obtain ⟨i, 𝔟, hFamily14, controlled_approx_of_same_point⟩ := exists_gen_approx2 j y (half_pos hε)
  obtain ⟨G, hGEqGen⟩ : ∃ G, G = ApproximableFamily.gen Λ (j + i) _ (hFamily14.inf2 (SaturatedFamily.const_finiteDegree_and_degree_zero A).1) := ⟨_, rfl⟩
  have hG : ValuedLattice.dist2 y G ≤ ε / 2 := by
    rw [hGEqGen, ApproximableFamily.gen_inf _ hFamily14 (SaturatedFamily.const_finiteDegree_and_degree_zero A).1, ← constantLift_eq_gen, ← inf_eq_left.2 hy]
    exact (ValuedLattice.valDist_inf_le _ _ _).trans controlled_approx_of_same_point
  have d₁ := ValuedLattice.valDist_map_le (ApproximableFamily.gradedJetMap j s c).mono (ApproximableFamily.val_gradedJetMap j s c) y G
  rw [show ApproximableFamily.gradedJetMap j s c G = ApproximableFamily.gradedJetMap j s c' G by
    rw [hGEqGen, ApproximableFamily.gradedJetMap_gen, ApproximableFamily.gradedJetMap_gen]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).gradedJet_eq (det_chartMatrix_ne_zero _)
      (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right)] at d₁
  linarith [ValuedLattice.valDist_triangle (ApproximableFamily.gradedJetMap j s c y) (ApproximableFamily.gradedJetMap j s c' G) (ApproximableFamily.gradedJetMap j s c' y),
    ValuedLattice.valDist_comm y G, ValuedLattice.valDist_map_le (ApproximableFamily.gradedJetMap j s c').mono (ApproximableFamily.val_gradedJetMap j s c') G y]

theorem approxMap_inf_split {c : LocalModels.CellDecomposition M} (hAB : A ⊓ B = ⊥) (hA : Filtration2.IsCellSplit c.z c.z' A)
    (hB : Filtration2.IsCellSplit c.z c.z' B) {x : ApproximableFamily Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    ApproximableFamily.gradedJetMap j s c x ⊓ A = ApproximableFamily.gradedJetMap j s c (x ⊓ ApproximableFamily.constantLift Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := ApproximableFamily.gradedJetMap (Λ := Λ) j s c
  have le_ack_iterate3 : F (x ⊓ ApproximableFamily.constantLift Λ A) ≤ A := (F.mono inf_le_right).trans (approxMap_constLift j s hA).le
  have hMapInfLeB : F (x ⊓ ApproximableFamily.constantLift Λ B) ≤ B := (F.mono inf_le_right).trans (approxMap_constLift j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := ValuedLattice.val_sup_add_val_inf2 P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), CompleteValuedLattice.val_bot, add_zero] at this
  have hValEqSumOfInf : val x = val (x ⊓ ApproximableFamily.constantLift Λ A) + val (x ⊓ ApproximableFamily.constantLift Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((ApproximableFamily.tendsto_val_inf_apply x _).add (ApproximableFamily.tendsto_val_inf_apply x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, ApproximableFamily.val_apply2]
  have hsup : F (x ⊓ ApproximableFamily.constantLift Λ A) ⊔ F (x ⊓ ApproximableFamily.constantLift Λ B) = F x := by
    refine ValuedLattice.eq_of_le_of_val_le (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split le_ack_iterate3 hMapInfLeB, ApproximableFamily.val_gradedJetMap, ApproximableFamily.val_gradedJetMap, ApproximableFamily.val_gradedJetMap, hValEqSumOfInf]
  rw [← hsup, sup_inf_assoc_of_le _ le_ack_iterate3,
    le_bot_iff.1 ((inf_le_inf_right A hMapInfLeB).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem gradedJet_step_inf_graded {e c c' : LocalModels.CellDecomposition M} (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t, Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t))
    (hc : Filtration2.CancelsOnSteps e.z e.z' c.z ∧ Filtration2.CancelsOnSteps e.z e.z' c.z')
    (hc' : Filtration2.CancelsOnSteps e.z e.z' c'.z ∧ Filtration2.CancelsOnSteps e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ gradedPiece e m = c'.z.step t ⊓ gradedPiece e m ∧
      c.z'.step t ⊓ gradedPiece e m = c'.z'.step t ⊓ gradedPiece e m) (t : ℝ) :
    (ξ.gradedJetSpace j s c).step t ⊓ gradedPiece e m = (ξ.gradedJetSpace j s c').step t ⊓ gradedPiece e m := by
  have hCompatibleSwap := c.of_equiv2.compatible_pairs_swap e.of_equiv2 hc.1 hc.2
  have hOtherCompatibleSwap := c'.of_equiv2.compatible_pairs_swap e.of_equiv2 hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ gradedPiece e m) ⊔ ((ξ.step t).1 u ⊓ combined_hypotheses e m) :=
    fun u => eq_piece_sup_complement (hξ u t) m
  have hGradedPieceCompatible : CellAgreement (gradedPiece e m) c c' := ⟨piece_isCellSplit_of_cancels c.of_equiv2 hCompatibleSwap.1 hCompatibleSwap.2 m,
    piece_isCellSplit_of_cancels c'.of_equiv2 hOtherCompatibleSwap.1 hOtherCompatibleSwap.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show ApproximableFamily.gradedJetMap j s c (ξ.step t) ⊓ _ = ApproximableFamily.gradedJetMap j s c' (ξ.step t) ⊓ _
  rw [approxMap_inf_split j s (piece_inf_complement_eq_bot e m) hGradedPieceCompatible.eval_pairing_cancels (complement_isCellSplit_of_cancels c.of_equiv2 hCompatibleSwap.1 hCompatibleSwap.2 m) hx,
    approxMap_inf_split j s (piece_inf_complement_eq_bot e m) hGradedPieceCompatible.stepAgree (complement_isCellSplit_of_cancels c'.of_equiv2 hOtherCompatibleSwap.1 hOtherCompatibleSwap.2 m) hx]
  exact hGradedPieceCompatible.gradedJetMap j s inf_le_right

theorem gradedJet_eq_of_shift {e c c' : LocalModels.CellDecomposition M} {cs : ℤ → LocalModels.CellDecomposition M} {k : ℤ → ℤ}
    (hc : GluedAlongPieces e c cs) (hc' : GluedAlongPieces e c' fun m => shiftCell (cs m) (k m)) (ξ : ProjectiveFiltration Λ M)
    (hξ : ∀ t, Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t)) (hk : ∀ m, Filtration2.CancelsOnSteps e.z e.z' (cs m).z ∧
      Filtration2.CancelsOnSteps e.z e.z' (cs m).z') : ξ.gradedJetSpace j s c' = ξ.gradedJetSpace j s c := by
  refine Filtration2.ext (funext fun t => eq_of_pieces_eq
    (ProjectiveFiltration.gradedJetSpace_cancels_of_eval ξ j s c' e.of_equiv2 hξ hc'.eval_pairing_cancels.1 hc'.eval_pairing_cancels.2 t)
    (ProjectiveFiltration.gradedJetSpace_cancels_of_eval ξ j s c e.of_equiv2 hξ hc.eval_pairing_cancels.1 hc.eval_pairing_cancels.2 t) fun m _ => ?_)
  rw [gradedJet_step_inf_graded j s ξ hξ hc'.eval_pairing_cancels (shiftCell_cancels hc.eval_pairing_cancels (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    ProjectiveFiltration.gradedJetSpace_translate ξ j s c (shiftCell c (k m)) (k m) rfl rfl]

end AuxiliaryTheory.PrimeCoordinates
