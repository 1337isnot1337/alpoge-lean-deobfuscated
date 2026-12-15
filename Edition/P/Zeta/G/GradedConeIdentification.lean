/- Reading edition
Shows basis lines split, evaluates sums of single supported functions, and identifies
untranslated cone sums of integer scaled indicator profiles with filtration images of
graded representations.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonals
public import P.CoordinateModels.E.ExtendedRepConesAndInvariance
public import P.CoordinateModels.D.DigitSplitOutsideOutputs

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.ProjectiveLineShells.GradedConeIdentification
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem linePoint_full (v : LevelVector p m) : AuxiliaryTheory.CoordinateModels.linearCombo v (m + 1) = toFamily2 v := by
  unfold AuxiliaryTheory.CoordinateModels.linearCombo
  simp

omit [Fact p.Prime] in
theorem linear_combo_zero (v : LevelVector p m) : AuxiliaryTheory.CoordinateModels.linearCombo v 0 = ⊥ := by
  unfold AuxiliaryTheory.CoordinateModels.linearCombo
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem basis_line_split (l : ℕ) : Split2 (1 : LinearGroup p m) (toFamily2 (basisVector l : LevelVector p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold diagonal2
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [NatPrimes.unit_generator_basis_vector, linePoint_full]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, NatPrimes.unit_generator_basis_vector, linePoint_full]
    · simp [h, linear_combo_zero]

theorem binomial_matrix_zero2 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomialMatrix (0 : R) Z = Z := by
  funext i
  simp only [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem gram_zero_right {X : Type*} [MetricSpace X] [MetricCone X] (z : X) : pairing2 z (0 : X) = 0 := by
  simp [pairing2, norm2]

theorem single_sum_apply {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem map_filtration_box_sum {R : Type} [CommRing R] {M N : FiniteRankModel.{0} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : FiniteRankModel.mapFiltration φ h (coneSum s u) = coneSum s fun l => FiniteRankModel.mapFiltration φ h (u l) := by
  unfold coneSum
  induction s.toList with
  | nil => simp [FiniteRankModel.isoTransfer_zero]
  | cons l L ih => simp [FiniteRankModel.isoTransfer_add, ih]

end ZetaTheory.ProjectiveLineShells.GradedConeIdentification

namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem cone_sum_eq_graded_up (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (b : Fin (r + 1) → ℕ) :
    finiteShellPoint S (m + 1) (fun i => b i • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : isWindowWeight p (indicatorWeight U) := ok.pf
  have hScaleSpec := S.flat_subcone_generated_by_extended_rep ok (ι := ι) (1 : LinearGroup p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m)) ∈
      {y | Cone (S.extendedRep (indicatorWeight U) lam ι '' {N | Split2 (1 : LinearGroup p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, GradedConeIdentification.basis_line_split l, rfl⟩)
  have hConeMem : ∀ α : Fin (r + 1), ZeroEstimates.layeredDigitSum S (m + 1) (b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))
      (fun ω => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) = ((b α : ℕ) : ℝ≥0) • S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector (α : ℕ) : LevelVector p m)) := by
    intro α
    have hE : Uniform2 (fun ω => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) := nondegenerate_basis
    have htop : S.G (ZeroEstimates.cut2 p ((b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) m -
        (b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (m + 1))) (m + 1) (m + 1) (fun ω => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector (α : ℕ) : LevelVector p m)) := by
      have e1 : ZeroEstimates.cut2 p ((b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) m -
          (b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • indicatorWeight U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [ZeroEstimates.cut2, ZeroEstimates.Cone.prefixProfile, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : indicatorWeight U μ = 0 := Set.indicator_of_notMem hμ _
          simp [ZeroEstimates.cut2, ZeroEstimates.Cone.prefixProfile, Set.indicator_apply, h0]
      rw [e1, S.generator_smul_weight hpf _ le_rfl hE, ← S.finiteBlockFiltration_linePoint hpf basisVector_is_basis_image le_rfl, GradedConeIdentification.linePoint_full,
        S.extendedRep_of_fg (Submodule.fg_span_singleton _)]
    unfold ZeroEstimates.layeredDigitSum
    rw [hScaleSpec.finsetBoxSum_eq_single (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : ZeroEstimates.cut2 p ((b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) j -
          (b α • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (j + 1)) = (0 : ℝ≥0) • indicatorWeight U := by
        funext μ
        simp [ZeroEstimates.cut2, ZeroEstimates.Cone.prefixProfile, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.generator_smul_weight hpf _ (by omega) hE, MetricCone.zero_smul']
  have hL : finiteShellPoint S (m + 1) (fun i => b i • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))
      (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0 =
      coneSum Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector (α : ℕ) : LevelVector p m)) := by
    unfold finiteShellPoint ZeroEstimates.Cone.coneSum2
    simp only [Int.cast_zero, GradedConeIdentification.binomial_matrix_zero2]
    exact congrArg _ (funext hConeMem)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with hkDef2
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [hkDef2, GradedConeIdentification.single_sum_apply]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent k).up =
      coneSum k.support fun l => ((k l).toNat : ℝ≥0) • S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m)) := by
    rw [grading_up_of_nonneg X hk, GradedConeIdentification.map_filtration_box_sum]
    refine finsetBoxSum_congr fun l _ => ?_
    rw [FiniteRankModel.isoTransfer_smul, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine hScaleSpec.ext (hScaleSpec.finsetBoxSum_mem fun α _ => hmem _ _) (hScaleSpec.finsetBoxSum_mem fun l _ => hmem _ _) fun z hz => ?_
  rw [hScaleSpec.sum_inner_le_inner_finset_box_sum hz fun α _ => hmem _ _, hScaleSpec.sum_inner_le_inner_finset_box_sum hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [hkDef2, GradedConeIdentification.single_sum_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [MetricCone.zero_smul', GradedConeIdentification.gram_zero_right]

end ZetaTheory.ProjectiveLineShells.TranslationTorus
