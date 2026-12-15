/- Reading edition
Builds shifted basis vectors in level sets, expresses reversed cone sums as translated
ones, adds profiles, and derives cancelling lifts and cancellation statements for reversed
cone sums.
-/

module

public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.G.GradedConeIdentification
public import P.Zeta.R.RelativeTangentOpposition
public import P.Zeta.N.NegativeIndexCancellation
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone.SplittingResults
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

namespace ShiftLifts

section JetIndex

variable {p : ℕ} [Fact p.Prime]

private theorem cancels_box_sum {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : GradingRep M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.CancelsOnSteps (u α)) : N.CancelsOnSteps (coneSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.CancelsOnSteps (u α)) → N.CancelsOnSteps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.of_equiv2.compatible_smul N.of_equiv2.compatible_left 0
    | cons a l ih =>
      intro hl
      exact N.of_equiv2.compatible_box (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem map_filtration_box_sum2 {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    FiniteRankModel.mapFiltration φ (hφ Unit) (coneSum s u) = coneSum s fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteRankModel.isoTransfer_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteRankModel.isoTransfer_add, ih]

private theorem triple_form_linear_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : SampleDomain) :
    PrimeCoordinates.tripleForm q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * PrimeCoordinates.tripleForm q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeCoordinates.tripleForm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul]
    simp only [ih]

private def shiftedBasisAt (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : LevelVector p m :=
  ∑ l : Fin (r + 1), pascalShiftMatrix r s α l • (basisVector (l : ℕ) : LevelVector p m)

private theorem shifted_basis_at_self (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    shiftedBasisAt p r m s α (α : ℕ) = 1 := by
  unfold shiftedBasisAt
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [pascalShiftMatrix, basisVector]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [basisVector, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem shifted_basis_at_primitive (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    IsPrimitive2 (shiftedBasisAt p r m s α) := by
  rw [CoordinateModels.isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceCoeffs, Finsupp.mapRange_apply, shifted_basis_at_self, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [slotCompression] at h1

private theorem shift_coords_eq_shifted_basis_at (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω) α) =
      coordForm ι (shiftedBasisAt p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [coordForm, shiftedBasisAt, triple_form_linear_sum, binomialMatrix, Matrix.mulVec, dotProduct]

private theorem cut_out_profile_step {r : ℕ} {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroEstimates.cut2 p (windowProfileFamily2 c U α j - windowProfileFamily2 c U α (j + 1)) = (c α j - c α (j + 1)) • indicatorWeight U := by
  funext μ
  simp only [ZeroEstimates.cut2, windowProfileFamily2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [AuxiliaryTheory.CoordinateModels.indicatorWeight, hμ]

private def constantIndexWeight (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem constant_index_weight_apply (r : ℕ) (l : Fin (r + 1)) : constantIndexWeight r (l : ℕ) = r := by
  unfold constantIndexWeight
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem shifted_basis_at_mem_level_set (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    shiftedBasisAt p r m s α ∈ levelSet p m (constantIndexWeight r) (r : ℤ) := by
  unfold shiftedBasisAt levelSet
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (constant_index_weight_apply r l)

private theorem shifted_basis_at_line_homogeneous (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    PositivelyHomogeneous (constantIndexWeight r) (linearCombo (shiftedBasisAt p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => linearCombo (shiftedBasisAt p r m s α) i ⊓ levelSet p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (shifted_basis_at_mem_level_set r m s α)))

theorem pascalShiftMatrix_zero {R : Type*} [CommRing R] (r : ℕ) : pascalShiftMatrix r (0 : R) = 1 := by
  ext i l
  simp only [pascalShiftMatrix, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have hNeL : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne hNeL with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem shift_zero_eq_cone_element {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ} (a : ProfileFamily r)
    (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) : finiteShellPoint S n a Z 0 = ZeroEstimates.Cone.coneSum2 S n a Z := by
  simp only [finiteShellPoint, binomialMatrix, Int.cast_zero, pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem reversed_cone_eq_translated_rev {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) :
    infinityShellPoint S n (windowProfileFamily2 y U) Z = finiteShellPoint S n (windowProfileFamily2 (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [shift_zero_eq_cone_element]
  rfl

end JetIndex

theorem nsmul_window_eq_window_profile_family {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [windowProfileFamily2, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem decreasing_truncated_constant_coeffs {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsTruncatedAntitone n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem truncated_add {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c) (hd : IsTruncatedAntitone n d) :
    IsTruncatedAntitone n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem weighted_profile_add {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : windowProfileFamily2 (c + d) U = windowProfileFamily2 c U + windowProfileFamily2 d U := by
  funext i j
  simp [windowProfileFamily2, add_smul]

theorem weighted_profile_index_complement {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    windowProfileFamily2 (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (windowProfileFamily2 y U + windowProfileFamily2 (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      windowProfileFamily2 y U + windowProfileFamily2 (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [windowProfileFamily2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end ShiftLifts

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

namespace ShiftLifts

theorem nondegenerate_appended : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := by
  have h := coord_forms_nondegenerate (p := p) (m := m) (ι := ι) (1 : LinearGroup p m) (r + 1)
  simpa [basisCoordForms, PrimeCoordinates.survives] using h

theorem exists_cancelling_lift_shift (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).CancelsOnSteps y ∧
      mapFilt hφ y = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) v := by
  classical
  have hγ : isWindowWeight p (indicatorWeight U) := isWindowWeight_identityIndicator hU.measurableSet hUI
  refine ⟨coneSum Finset.univ fun α : Fin (r + 1) => coneSum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (linearCombo (shiftedBasisAt p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact cancels_box_sum _ _ _ fun α _ => cancels_box_sum _ _ _ fun j _ =>
      (X.leftComponent _).of_equiv2.compatible_smul (X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) (shifted_basis_at_line_homogeneous r m _ α (j + 1))) _
  · show FiniteRankModel.mapFiltration φ (hφ Unit) _ = _
    rw [map_filtration_box_sum2]
    unfold finiteShellPoint ZeroEstimates.Cone.coneSum2
    congr 1
    funext α
    rw [map_filtration_box_sum2]
    unfold ZeroEstimates.layeredDigitSum coneSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (linearCombo (shiftedBasisAt p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimitive2 (shiftedBasisAt p r m (v : ZMod (p ^ (m + 1))) α) := shifted_basis_at_primitive r m _ α
    have hE := shift_coords_eq_shifted_basis_at (p := p) ι r m v α
    rw [FiniteRankModel.isoTransfer_smul, hX (linearCombo (shiftedBasisAt p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.extendedRep_of_fg hN,
      S.finiteBlockFiltration_linePoint hγ hu hj', cut_out_profile_step hUI, ← S.generator_smul_weight hγ _ hj' (nondegenerate_of_primitive (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem relative_tangent_cancels_shift (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    Filtration2.CancelsOnSteps (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0)
      (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up)
      (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hTorusEq : finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact TranslationTorus.cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).down2 := by
    rw [onesWeightVector, X.gradingOf_neg]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := exists_cancelling_lift_shift S ι hφ (c := c) hU hUI hX v
  have hEvalEq : finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) v = mapFilt hφ y := hyΦ.symm
  rw [hTorusEq, hneg, hEvalEq]
  exact (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff φ (hφ Unit)).2 hy

end ShiftLifts

theorem reversed_cone_cancels (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y) (hfy : isModuliDominated p (windowProfileFamily2 y U)) :
    infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) =
        (indexTwistedGrading hφ (X := X) r).down2 ⊞₂
          ((infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) ⊞₂
              finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) ⊞₂
            (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up)) ∧
      (indexTwistedGrading hφ (X := X) r).CancelsOnSteps
        ((infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) ⊞₂
            finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) ⊞₂
          (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up)) := by
  classical
  have hIndetNondeg : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := ShiftLifts.nondegenerate_appended ι
  have hUMeas : MeasurableSet U := hU.measurableSet
  have hyr : IsTruncatedAntitone (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := ShiftLifts.decreasing_truncated_constant_coeffs (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := ShiftLifts.decreasing_truncated_constant_coeffs (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have hCount := ShiftLifts.decreasing_truncated_constant_coeffs (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : descendingProfileFamily r (m + 1) (indicatorWeight U) =
      windowProfileFamily2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    ShiftLifts.nsmul_window_eq_window_profile_family (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have hTorusEq : constantProfileFamily r (m + 1) (indicatorWeight U) = windowProfileFamily2 (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    ShiftLifts.nsmul_window_eq_window_profile_family (fun _ : Fin (r + 1) => r) (m + 1) U
  have hSumEq : (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    ShiftLifts.nsmul_window_eq_window_profile_family (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (indexTwistedGrading hφ (X := X) r).down2 =
      finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => basisCoordForms (m := m) ι r α ω) 0 := by
    rw [(twisted_grading_up_eq S ι hφ hU hUI ok hX).1, hSumEq]
  have hBase := RepGram.relative_tangent_opposite_rep S ι hφ (r := r) hU hUI ok hX
  have hRev := ShiftLifts.relative_tangent_cancels_shift S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have hUpper := ShiftLifts.relative_tangent_cancels_shift S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have hLower := ShiftLifts.relative_tangent_cancels_shift S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have hyrBound := RenamingEquivariance.isDecreasingTable_restrict hyr hUMeas hUI
  have huBound := RenamingEquivariance.isDecreasingTable_restrict hu hUMeas hUI
  have hdBound := RenamingEquivariance.isDecreasingTable_restrict hd hUMeas hUI
  have tV := RenamingEquivariance.isDecreasingTable_restrict hCount hUMeas hUI
  have hRevSum : IsDecreasingTable (m + 1) (windowProfileFamily2 (fun i => y (Fin.rev i)) U +
      windowProfileFamily2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← ShiftLifts.weighted_profile_add]
    exact RenamingEquivariance.isDecreasingTable_restrict (ShiftLifts.truncated_add hyr hu) hUMeas hUI
  have a1 := nodeShellPoint_add S hyrBound huBound hIndetNondeg (some 0)
  have a2 := nodeShellPoint_add S hdBound hRevSum hIndetNondeg (some 0)
  have a3 := nodeShellPoint_add S hyrBound tV hIndetNondeg (some 0)
  simp only [nodeShellPoint] at a1 a2 a3
  have e1 : finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂
        (finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i => y (Fin.rev i)) U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂
          finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => basisCoordForms (m := m) ι r α ω) 0) =
      finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i => y (Fin.rev i)) U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂
        finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, ShiftLifts.weighted_profile_index_complement, hTorusEq, a3]
  have kY := NegIndexCancellation.rep_cancels_translated_cone S ι hφ hU hUI ok hX hyr
  have hFiltered := NegIndexCancellation.rep_cancels_translated_cone S ι hφ hU hUI ok hX hu
  have hCancels : Filtration2.CancelsOnSteps (indexTwistedGrading hφ (X := X) r).up (indexTwistedGrading hφ (X := X) r).down2
      (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up) :=
    (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff φ (hφ Unit)).2 (X.gradingOf_cancels _ _).1
  rw [ShiftLifts.reversed_cone_eq_translated_rev, hUT, hdn]
  refine ⟨?_, (indexTwistedGrading hφ (X := X) r).of_equiv2.compatible_box ((indexTwistedGrading hφ (X := X) r).of_equiv2.compatible_box kY hFiltered) hCancels⟩
  calc _ = finiteShellPoint S (m + 1) (windowProfileFamily2 (fun i => y (Fin.rev i)) U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂
          finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂
          FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up := (hBase.box_opposite_cancel hRev).symm
    _ = _ := by rw [← e1]
    _ = _ := hBase.symm.box_add_assoc hLower.symm (hBase.compatible_box hRev hUpper).symm

end ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone.SplittingResults
