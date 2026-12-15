/- Reading edition
Constructs a lift fixed under the constant index weight grading whose image equals the
translated cone sum, via shifted basis vectors lying in a level set and homogeneous lines.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus.PositiveShiftLift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

section Composition

variable {p : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)}

private theorem cancels_zero2 (N : GradingRep Ω) : N.CancelsOnSteps 0 := (N.of_equiv2.compatible_iff_inner_add_eq_zero 0).2 (by simp)

private theorem bound_at_smul3 {N : GradingRep Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.PrimeFiltrationFamily p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.PrimeFiltrationFamily p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using GradingRep.PrimeFiltrationFamily.of_cancels (N := N) (p := p) (D := D) (cancels_zero2 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Filtration2.smul_step_of_ne_zero ha, Filtration2.smul_step_of_ne_zero ha, e]
    exact h1

private theorem eventual_family_smul3 {N : GradingRep Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily N p y) (a : ℝ≥0) :
    PrimeEventualFamily N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => bound_at_smul3 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem eventual_family_box_sum3 {N : GradingRep Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, PrimeEventualFamily N p fun _ (_ : Unit) => u i) : PrimeEventualFamily N p fun _ (_ : Unit) => coneSum s u := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact PrimeEventualFamily.of_cancels fun _ _ => cancels_zero2 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem map_filtration_box_sum5 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    FiniteRankModel.mapFiltration φ (hφ Unit) (coneSum s u) = coneSum s fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteRankModel.isoTransfer_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteRankModel.isoTransfer_add, ih]

private theorem triple_form_linear_sum3 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : SampleDomain) :
    PrimeCoordinates.tripleForm q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * PrimeCoordinates.tripleForm q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeCoordinates.tripleForm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul]
    simp only [ih]

private def shiftedBasisVector (p r m : ℕ) (α : Fin (r + 1)) : LevelVector p m :=
  ∑ l : Fin (r + 1), pascalShiftMatrix r (1 : ZMod (p ^ (m + 1))) α l • (basisVector (l : ℕ) : LevelVector p m)

private theorem shifted_basis_vector_self2 (r m : ℕ) (α : Fin (r + 1)) : shiftedBasisVector p r m α (α : ℕ) = 1 := by
  unfold shiftedBasisVector
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [pascalShiftMatrix, basisVector]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [basisVector, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem shifted_basis_vector_primitive2 (r m : ℕ) (α : Fin (r + 1)) : IsPrimitive2 (shiftedBasisVector p r m α) := by
  rw [CoordinateModels.isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceCoeffs, Finsupp.mapRange_apply, shifted_basis_vector_self2, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [slotCompression] at h1

private theorem shift_coords_eq_shifted_basis2 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω) α) =
      coordForm ι (shiftedBasisVector p r m α) := by
  funext ω
  simp only [coordForm, shiftedBasisVector, triple_form_linear_sum3, binomialMatrix, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem cut_out_profile_step5 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroEstimates.cut2 p (windowProfileFamily2 c U α j - windowProfileFamily2 c U α (j + 1)) = (c α j - c α (j + 1)) • indicatorWeight U := by
  funext μ
  simp only [ZeroEstimates.cut2, windowProfileFamily2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [AuxiliaryTheory.CoordinateModels.indicatorWeight, hμ]


private theorem cancels_box_sum3 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : GradingRep M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.CancelsOnSteps (u α)) : N.CancelsOnSteps (coneSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.CancelsOnSteps (u α)) → N.CancelsOnSteps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.of_equiv2.compatible_smul N.of_equiv2.compatible_left 0
    | cons a l ih =>
      intro hl
      exact N.of_equiv2.compatible_box (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def constantIndexWeight2 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem constant_index_weight_apply2 (r : ℕ) (l : Fin (r + 1)) : constantIndexWeight2 r (l : ℕ) = r := by
  unfold constantIndexWeight2
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem shifted_basis_mem_level_set (r m : ℕ) (α : Fin (r + 1)) : shiftedBasisVector p r m α ∈ levelSet p m (constantIndexWeight2 r) (r : ℤ) := by
  unfold shiftedBasisVector levelSet
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (constant_index_weight_apply2 r l)

private theorem shifted_basis_line_homogeneous (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    PositivelyHomogeneous (constantIndexWeight2 r) (linearCombo (shiftedBasisVector p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => linearCombo (shiftedBasisVector p r m α) i ⊓ levelSet p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (shifted_basis_mem_level_set r m α)))

end Composition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem exists_cancelling_lift (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) :
    ∃ y : Ω.F, (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).CancelsOnSteps y ∧
      mapFilt hφ y = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 1 := by
  classical
  have hγ : isWindowWeight p (indicatorWeight U) := isWindowWeight_identityIndicator hU.measurableSet hUI
  refine ⟨coneSum Finset.univ fun α : Fin (r + 1) => coneSum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (linearCombo (shiftedBasisVector p r m α) (j + 1)), ?_, ?_⟩
  · exact cancels_box_sum3 _ _ _ fun α _ => cancels_box_sum3 _ _ _ fun j _ =>
      (X.leftComponent _).of_equiv2.compatible_smul (X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) (shifted_basis_line_homogeneous r m α (j + 1))) _
  · show FiniteRankModel.mapFiltration φ (hφ Unit) _ = _
    rw [map_filtration_box_sum5]
    unfold finiteShellPoint ZeroEstimates.Cone.coneSum2
    congr 1
    funext α
    rw [map_filtration_box_sum5]
    unfold ZeroEstimates.layeredDigitSum coneSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (linearCombo (shiftedBasisVector p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimitive2 (shiftedBasisVector p r m α) := shifted_basis_vector_primitive2 r m α
    have hE := shift_coords_eq_shifted_basis2 (p := p) ι r m α
    rw [FiniteRankModel.isoTransfer_smul, hX (linearCombo (shiftedBasisVector p r m α) (j + 1)) (Or.inl hN), S.extendedRep_of_fg hN, S.finiteBlockFiltration_linePoint hγ hu hj',
      cut_out_profile_step5 hUI, ← S.generator_smul_weight hγ _ hj' (nondegenerate_of_primitive (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end ZetaTheory.ProjectiveLineShells.TranslationTorus.PositiveShiftLift
