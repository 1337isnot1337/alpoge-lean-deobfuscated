/- Reading edition
Proves that eventually bounded families are stable under scaling, box sums and dimension
preserving maps, and defines binomial level vectors to express translated coordinates and
cut out profile steps.
-/

module
public import P.Zeta.T.TorusTwistApproximation
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.G.GradingEventualProperties
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonals
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.CoordinateModels.N.NondegenerateDigitsAndPrimitiveVectors
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
public import P.PrimeCoordinates.L.LevelFunctionsAndMixedDigitLifts
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments.EventualBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

theorem box_sum_congr {K : Type} [Field K] {M : FiniteRankModel.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  unfold coneSum
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem map_filt_box_sum {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : mapFilt h (coneSum s u) = coneSum s fun i => mapFilt h (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact FiniteRankModel.isoTransfer_zero _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (FiniteRankModel.isoTransfer_add _ _ _ _).trans (congrArg (mapFilt h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem cancels_on_steps_zero2 {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : GradingRep Ω) : N.CancelsOnSteps 0 := (N.of_equiv2.compatible_iff_inner_add_eq_zero 0).2 (by simp)

theorem bound_at_smul {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.PrimeFiltrationFamily p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.PrimeFiltrationFamily p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using GradingRep.PrimeFiltrationFamily.of_cancels (N := N) (p := p) (D := D) (cancels_on_steps_zero2 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Filtration2.smul_step_of_ne_zero ha, Filtration2.smul_step_of_ne_zero ha, e]
    exact h1

theorem eventual_family_smul {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep Ω} {y : Ω.F} (h : PrimeEventualFamily N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    PrimeEventualFamily N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => bound_at_smul ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem eventual_family_box_sum {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, PrimeEventualFamily N p fun _ (_ : Unit) => u i) : PrimeEventualFamily N p fun _ (_ : Unit) => coneSum s u := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact PrimeEventualFamily.of_cancels fun _ _ => cancels_on_steps_zero2 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem eventual_family_map {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) {y : M.F}
    (hy : PrimeEventualFamily N p fun _ (_ : Unit) => y) : PrimeEventualFamily (N.map h) p fun _ (_ : Unit) => mapFilt h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (GradingRep.PrimeFiltrationFamily.map_iff2 h).2 (hD i)⟩

def binomialVector {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : LevelVector p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (basisVector l : LevelVector p m)

theorem binomial_level_vector_self {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (binomialVector (p := p) (m := m) r i) i = 1 := by
  simp [binomialVector, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem shift_one_coords_eq_binomial {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => basisCoordForms (p := p) (m := m) ι r β ω) i) =
      coordForm ι (binomialVector (p := p) (m := m) r i) := by
  funext ω
  rw [binomialVector, coordForm, MixedLift.direct_sum_transpose_mul_form]
  simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct, basisCoordForms, AuxiliaryTheory.PrimeCoordinates.ratio_scalar_descends]

theorem cut_out_profile_step2 {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    ZeroEstimates.cut2 p (windowProfileFamily2 c U i k - windowProfileFamily2 c U i (k + 1)) = (c i k - c i (k + 1)) • AuxiliaryTheory.CoordinateModels.indicatorWeight U := by
  funext μ
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, windowProfileFamily2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [ZeroEstimates.cut2, hμ, AuxiliaryTheory.CoordinateModels.indicatorWeight, hU]

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments.EventualBounds

namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem translated_rep_eventually_bounded (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c) :
    PrimeEventualFamily (indexTwistedGrading hφ (X := X) r) p fun _ (_ : Unit) => finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (ZeroEstimates.cut2 p (windowProfileFamily2 c U α k - windowProfileFamily2 c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => basisCoordForms ι r β ω) α) =
        mapFilt hφ ((c α k - c α (k + 1)) • X.ζ (linearCombo (EventualBounds.binomialVector (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : IsPrimitive2 (EventualBounds.binomialVector (p := p) (m := m) r α) := basis_image_of_coord_eq_one (EventualBounds.binomial_level_vector_self r α)
    have hfg : (linearCombo (EventualBounds.binomialVector (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [EventualBounds.cut_out_profile_step2 hUI, EventualBounds.shift_one_coords_eq_binomial]
    show _ = FiniteRankModel.mapFiltration φ (hφ Unit) _
    rw [FiniteRankModel.isoTransfer_smul, hX _ (Or.inl hfg), S.extendedRep_of_fg hfg, S.finiteBlockFiltration_linePoint ok.pf hu hk',
      S.generator_smul_weight ok.pf _ hk' (nondegenerate_of_primitive (ι := ι) hu)]
  have key : finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1 =
      mapFilt hφ (coneSum Finset.univ fun α : Fin (r + 1) => coneSum (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (linearCombo (EventualBounds.binomialVector (p := p) (m := m) r α) (k + 1))) := by
    rw [EventualBounds.map_filt_box_sum, finiteShellPoint, ZeroEstimates.Cone.coneSum2]
    refine EventualBounds.box_sum_congr fun α _ => ?_
    rw [EventualBounds.map_filt_box_sum, ZeroEstimates.layeredDigitSum]
    exact EventualBounds.box_sum_congr (hcell α)
  rw [key]
  exact EventualBounds.eventual_family_map (N := X.leftComponent (-indexWeightVector r)) hφ
    (EventualBounds.eventual_family_box_sum _ fun α => EventualBounds.eventual_family_box_sum _ fun k => EventualBounds.eventual_family_smul (ZetaTheory.ProjectiveLineShells.primeEventual_of_basis_element X _ _ _) _)

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments

end
