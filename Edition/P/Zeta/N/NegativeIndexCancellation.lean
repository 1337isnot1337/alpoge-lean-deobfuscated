/- Reading edition
Shows that the representation graded by the negative index weight cancels translated cone
sums of truncated profiles, using level set membership of basis vectors, homogeneity, and
compatibility of box sums with maps.
-/

module
public import P.Zeta.T.TorusTwistApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.NegIndexCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

section ScaledLevelEstimates

variable {p : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)}

private theorem translation_matrix_zero {R : Type*} [CommRing R] (r : ℕ) : pascalShiftMatrix r (0 : R) = 1 := by
  ext i l
  simp only [pascalShiftMatrix, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem binomial_matrix_int_cast_zero2 {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    binomialMatrix ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [binomialMatrix, translation_matrix_zero]

private theorem index_weight_apply (r : ℕ) (l : Fin (r + 1)) : indexWeightVector r (l : ℕ) = l := by
  unfold indexWeightVector
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem basis_vector_mem_neg_level_set (r m : ℕ) (α : Fin (r + 1)) :
    (basisVector (α : ℕ) : LevelVector p m) ∈ levelSet p m (-indexWeightVector r) (-(α : ℤ)) := by
  unfold levelSet
  simp only [basisVector]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-indexWeightVector r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, index_weight_apply]

private theorem basis_vector_line_homogeneous (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    PositivelyHomogeneous (-indexWeightVector r) (linearCombo (basisVector (α : ℕ) : LevelVector p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => linearCombo (basisVector (α : ℕ) : LevelVector p m) i ⊓ levelSet p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (basis_vector_mem_neg_level_set r m α)))

private theorem is_primitive_basis_vector2 (m : ℕ) (a : ℕ) : IsPrimitive2 (basisVector a : LevelVector p m) := by
  rw [CoordinateModels.isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [reduceCoeffs, basisVector, slotCompression] at h1

private theorem cancels_box_sum2 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : GradingRep M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.CancelsOnSteps (u α)) : N.CancelsOnSteps (coneSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.CancelsOnSteps (u α)) → N.CancelsOnSteps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.of_equiv2.compatible_smul N.of_equiv2.compatible_left 0
    | cons a l ih =>
      intro hl
      exact N.of_equiv2.compatible_box (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem map_filtration_box_sum3 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    FiniteRankModel.mapFiltration φ (hφ Unit) (coneSum s u) = coneSum s fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteRankModel.isoTransfer_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteRankModel.isoTransfer_add, ih]

private theorem cut_out_profile_step3 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroEstimates.cut2 p (windowProfileFamily2 c U α j - windowProfileFamily2 c U α (j + 1)) = (c α j - c α (j + 1)) • indicatorWeight U := by
  funext μ
  simp only [ZeroEstimates.cut2, windowProfileFamily2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [AuxiliaryTheory.CoordinateModels.indicatorWeight, hμ]

end ScaledLevelEstimates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem rep_cancels_translated_cone (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y) :
    Filtration2.CancelsOnSteps (indexTwistedGrading hφ (X := X) r).up (indexTwistedGrading hφ (X := X) r).down2
      (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms ι r α ω) 0) := by
  classical
  have hγ : isWindowWeight p (indicatorWeight U) := isWindowWeight_identityIndicator hU.measurableSet hUI
  have hShiftedBoxSum : (X.leftComponent (-indexWeightVector r)).CancelsOnSteps (coneSum Finset.univ fun α : Fin (r + 1) =>
      coneSum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (linearCombo (basisVector (α : ℕ) : LevelVector p m) (j + 1))) :=
    cancels_box_sum2 _ _ _ fun α _ => cancels_box_sum2 _ _ _ fun j _ =>
      (X.leftComponent _).of_equiv2.compatible_smul (X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) (basis_vector_line_homogeneous r m α (j + 1))) _
  have hPhiBoxSum : FiniteRankModel.mapFiltration φ (hφ Unit) (coneSum Finset.univ fun α : Fin (r + 1) =>
      coneSum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (linearCombo (basisVector (α : ℕ) : LevelVector p m) (j + 1))) =
      finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms ι r α ω) 0 := by
    rw [map_filtration_box_sum3]
    unfold finiteShellPoint ZeroEstimates.Cone.coneSum2
    congr 1
    funext α
    rw [map_filtration_box_sum3]
    unfold ZeroEstimates.layeredDigitSum coneSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (linearCombo (basisVector (α : ℕ) : LevelVector p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimitive2 (basisVector (α : ℕ) : LevelVector p m) := is_primitive_basis_vector2 m _
    have hE : (fun ω => binomialMatrix ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => basisCoordForms ι r l ω) α) =
        coordForm ι (basisVector (α : ℕ) : LevelVector p m) := by
      funext ω
      rw [binomial_matrix_int_cast_zero2]
      rfl
    rw [FiniteRankModel.isoTransfer_smul, hX (linearCombo (basisVector (α : ℕ) : LevelVector p m) (j + 1)) (Or.inl hN), S.extendedRep_of_fg hN, S.finiteBlockFiltration_linePoint hγ hu hj',
      cut_out_profile_step3 hUI, ← S.generator_smul_weight hγ _ hj' (nondegenerate_of_primitive (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← hPhiBoxSum]
  exact (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff φ (hφ Unit)).2 hShiftedBoxSum

end ZetaTheory.ProjectiveLineShells.NegIndexCancellation
