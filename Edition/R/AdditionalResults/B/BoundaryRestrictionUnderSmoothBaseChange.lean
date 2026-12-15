/- Reading edition
Constructs induced morphisms of boundary subschemes and combines prefix agreement,
boundary equivalence and base change hypotheses to compare two restricted resolution
sequences.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem head_tail_eq_of_take_succ_eq {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem get_eq_of_take_succ_eq_aux {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ hTakeEq2 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (head_tail_eq_of_take_succ_eq 0 a b t₁ t₂ hTakeEq2).1
  | succ j ih =>
    intro l₁ l₂ hTakeEq2 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (head_tail_eq_of_take_succ_eq (j + 1) a b t₁ t₂ hTakeEq2).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem get_eq_of_take_succ_eq {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (hTakeEq2 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  get_eq_of_take_succ_eq_aux j l₁ l₂ hTakeEq2 h₁ h₂

private theorem filter_comap_eq_filter_comap_filter {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals (l.map fun D => D.comap f) =
      ResolutionProblem.removeUnitIdeals ((ResolutionProblem.removeUnitIdeals l).map fun D => D.comap f) := by
  unfold ResolutionProblem.removeUnitIdeals
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem ResolutionProblem.BoundaryEquiv.comap2 {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv E E') :
    ResolutionProblem.BoundaryEquiv (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [ResolutionProblem.boundary_equiv_iff] at h ⊢
  rw [filter_comap_eq_filter_comap_filter f E, filter_comap_eq_filter_comap_filter f E', h]

private theorem filter_cons_eq_of_filter_eq {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : ResolutionProblem.removeUnitIdeals s = ResolutionProblem.removeUnitIdeals t) :
    ResolutionProblem.removeUnitIdeals (a :: s) = ResolutionProblem.removeUnitIdeals (a :: t) := by
  simp only [ResolutionProblem.removeUnitIdeals] at h
  simp only [ResolutionProblem.removeUnitIdeals]
  rw [List.filter_cons, List.filter_cons, h]

private theorem filter_eq_of_filter_cons_eq {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : ResolutionProblem.removeUnitIdeals (a :: s) = ResolutionProblem.removeUnitIdeals (a :: t)) :
    ResolutionProblem.removeUnitIdeals s = ResolutionProblem.removeUnitIdeals t := by
  simp only [ResolutionProblem.removeUnitIdeals] at h
  simp only [ResolutionProblem.removeUnitIdeals]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem filter_erase_idx_eq_of_take_eq {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      ResolutionProblem.removeUnitIdeals E = ResolutionProblem.removeUnitIdeals E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      ResolutionProblem.removeUnitIdeals (E.eraseIdx j) = ResolutionProblem.removeUnitIdeals (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h hTakeEq2
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at hTakeEq2
    | cons a s =>
      cases E' with
      | nil => simp at hTakeEq2
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at hTakeEq2
        obtain ⟨hab, -⟩ := hTakeEq2
        subst hab
        exact filter_eq_of_filter_cons_eq h
  | succ j ih =>
    intro E E' h hTakeEq2
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at hTakeEq2
    | cons a s =>
      cases E' with
      | nil => simp at hTakeEq2
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at hTakeEq2
        obtain ⟨hab, hEqSnd⟩ := hTakeEq2
        subst hab
        exact filter_cons_eq_of_filter_eq (ih s t (filter_eq_of_filter_cons_eq h) hEqSnd)

theorem ResolutionProblem.BoundaryEquiv.erase_idx_of_take_eq {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') (j : ℕ)
    (hTakeEq2 : List.take (j + 1) E = List.take (j + 1) E') :
    ResolutionProblem.BoundaryEquiv (E.eraseIdx j) (E'.eraseIdx j) :=
  (ResolutionProblem.boundary_equiv_iff _ _).2
    (filter_erase_idx_eq_of_take_eq j E E' ((ResolutionProblem.boundary_equiv_iff _ _).1 h) hTakeEq2)

theorem surjective_of_pullback {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace BoundaryStepCompatibility

private theorem ker_le_of_subscheme_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem exists_subscheme_comap_map {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_le_of_subscheme_comap h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_le_of_subscheme_comap h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def subschemeComapMap {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (exists_subscheme_comap_map h D D' hD).choose

theorem subscheme_map_comm {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    subschemeComapMap h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (exists_subscheme_comap_map h D D' hD).choose_spec.1

theorem comap_subscheme_comap_map {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (subschemeComapMap h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (exists_subscheme_comap_map h D D' hD).choose_spec.2 I₀

private theorem map_comap_subscheme_list {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (subschemeComapMap h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [comap_subscheme_comap_map h D D' hD I, ih]

theorem boundary_equiv_subscheme_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : ResolutionProblem.BoundaryEquiv M' (M.map fun I => I.comap h)) :
    ResolutionProblem.BoundaryEquiv (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (subschemeComapMap h D D' hD)) := by
  rw [← map_comap_subscheme_list h D D' hD M]
  exact hM.comap2 D'.subschemeι

def componentLocusIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' orderLocus I m})
    (Classical.propDecidable _)
    (fun idx =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' orderLocus I m},
                is_open' := idx } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem boundary_ideal_eq_component_locus (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundaryComponentIdeal T j hj = componentLocusIdeal T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold componentLocusIdeal
  split_ifs with h
  · exact boundaryComponentIdeal_of_open T j hj h
  · exact boundaryComponentIdeal_of_not_open T j hj h

structure BoundaryBaseChangeHypotheses : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  order_locus_comap_smooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ m : ℕ, orderLocus (T.ideal.comap h) m = ⇑h ⁻¹' orderLocus T.ideal m
  comap_subscheme_isPullback : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (subschemeComapMap h D D' hD) D'.subschemeι D.subschemeι h
  smooth_snd_of_is_pullback : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  baseChangeDim : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
          T.OrderBoundedByMult →
          boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h →
            identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
              (identityBlowupTransformIdeal T j hj).comap h
  baseChangeSmooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
          T.OrderBoundedByMult →
          boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h →
            ResolutionProblem.BoundaryEquiv
              (List.take (E'.length - 1)
                ((identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)))
  baseChangeStd : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
            boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h

def boundaryRestrictionMap (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (restrictedBoundaryProblem T j hj I₀ E₀).scheme :=
  subschemeComapMap h (T.boundary.get ⟨j, hj⟩) D' hD

theorem boundary_restriction_is_pullback (hbc : BoundaryBaseChangeHypotheses.{u}) (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (boundaryRestrictionMap T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.comap_subscheme_isPullback _ _ h _ D' hD

theorem boundary_get_eq_comap_of_take_eq (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hIndexLt7 : j < E'.length)
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary) :
    E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.pullbackAlong Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    ResolutionProblem.pullback_along_boundary T Y q h
  have hTakeEq : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [hTakeEq2, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [get_eq_of_take_succ_eq E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j hTakeEq hIndexLt7 hlen]
  simp

private theorem component_locus_ideal_congr {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    componentLocusIdeal I m D = componentLocusIdeal I m D' := by
  rw [hD]

theorem boundary_ideal_eq_of_take_eq (T : ResolutionProblem.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hIndexLt7 : j < E'.length) (hj' : j < (T.pullbackAlong Y q h).boundary.length)
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary) :
    boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
      boundaryComponentIdeal (T.pullbackAlong Y q h) j hj' := by
  have hGetEq : E'.get ⟨j, hIndexLt7⟩ = ((T.pullbackAlong Y q h).boundary).get ⟨j, hj'⟩ :=
    get_eq_of_take_succ_eq E' ((T.pullbackAlong Y q h).boundary) j hTakeEq2 hIndexLt7 hj'
  rw [boundary_ideal_eq_component_locus ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7,
    boundary_ideal_eq_component_locus (T.pullbackAlong Y q h) j hj']
  exact component_locus_ideal_congr _ _ hGetEq

theorem comap_ne_top_of_surjective (hbc : BoundaryBaseChangeHypotheses.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (hDataZ : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z hDataZ

theorem order_locus_eq_preimage_of_smooth (hbc : BoundaryBaseChangeHypotheses.{u}) (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal m = ⇑h ⁻¹' orderLocus T.ideal m :=
  hbc.order_locus_comap_smooth T hV Y q h hq m

theorem identity_comap_ideal_base_change (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E') = (identityPullbackIdeal T).comap h := by
  have h1 : ((T.pullbackAlong Y q h).withBoundary E').ideal = (T.pullbackAlong Y q h).ideal :=
    ResolutionProblem.with_boundary_ideal (T.pullbackAlong Y q h) E'
  have h2 : (T.pullbackAlong Y q h).ideal = T.ideal.comap h :=
    ResolutionProblem.pullback_along_ideal T Y q h
  simp [identityPullbackIdeal, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem take_length_sub_one_erase_idx {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem erased_boundary_equiv_comap (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hIndexLt7 : j < E'.length) :
    ResolutionProblem.BoundaryEquiv
      (List.take (E'.length - 1)
        ((identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.pullbackAlong Y q h).boundary : List Y.IdealSheafData) :=
    (ResolutionProblem.pullback_along_boundary T Y q h).symm
  have hBoundaryRel : ResolutionProblem.BoundaryEquiv
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (ResolutionProblem.boundary_equiv_iff _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => ResolutionProblem.removeUnitIdeals l) hpb).trans
        ((ResolutionProblem.boundary_equiv_iff _ _).1 hBoundaryEquiv))
  have hTakeEq : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    hTakeEq2.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : ResolutionProblem.removeUnitIdeals (E'.eraseIdx j)
      = ResolutionProblem.removeUnitIdeals
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (ResolutionProblem.boundary_equiv_iff _ _).1 (hBoundaryRel.symm.erase_idx_of_take_eq j hTakeEq)
  have hEraseIdx : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have hBoundaryCoe : ((identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E')) : List Y.IdealSheafData)
      = E' :=
    (identity_pullback_boundary_eq ((T.pullbackAlong Y q h).withBoundary E')).trans
      (ResolutionProblem.with_boundary_boundary (T.pullbackAlong Y q h) E')
  have hTakeEq3 : List.take (E'.length - 1)
        (((identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) hBoundaryCoe).trans
      (take_length_sub_one_erase_idx E' j hIndexLt7)
  have hTakeErase : List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (identity_pullback_boundary_eq T)).trans
      (take_length_sub_one_erase_idx T.boundary j hj)
  exact (ResolutionProblem.boundary_equiv_iff _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => ResolutionProblem.removeUnitIdeals l) hTakeEq3).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => ResolutionProblem.removeUnitIdeals l) hEraseIdx))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          ResolutionProblem.removeUnitIdeals
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) hTakeErase.symm))

theorem boundary_ideal_comap_of_smooth (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) (j : ℕ)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : (T.pullbackAlong Y q h).Valid3) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h :=
  (boundary_ideal_eq_of_take_eq T j Y q h E' hIndexLt7 hj' hTakeEq2).trans
    (hAlgorithm.morphismCompatibility T hV Y q h hq hV' j hj hj')

theorem identity_blowup_of_boundary_comap (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) (j : ℕ)
    (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3) (hj : j < T.boundary.length)
    (hIndexLt7 : j < E'.length)
    (heq : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h) :
    isBlowup (𝟙 Y) ((boundaryComponentIdeal T j hj).comap h) := by
  rw [← heq]
  exact hAlgorithm.identity_is_boundary_blowup _ hV' j hIndexLt7

private theorem sequence_heq_of_input_eq (L : ResolutionAlgorithm.{u}) {S₁ S₂ : ResolutionProblem.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toBlowupSequence2 (L S₂).toBlowupSequence2 := by
  cases hS
  exact HEq.refl _

private theorem sequence_base_change_of_heq {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : BlowupSequence2 X)
    {B₁ B₂ : BlowupSequence2 X'} (hB : HEq B₁ B₂) (h : IsSequencePullback φ B₁ B) :
    IsSequencePullback φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem identity_restriction_base_change (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) (n : ℕ)
    (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n)
    (hO : T.OrderBoundedByMult) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (hj : j < T.boundary.length) (hcs : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (hDimLe15 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length)
    (hcs' : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
    (hDataZ : boundaryComponentIdeal T j hj = ⊤)
    (hZ' : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = ⊤) :
    IsSequencePullback
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
        (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
      (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
      (L (boundaryProblemOfTop T j hj)).toBlowupSequence2 := by
  have hD : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2
  have hpb : IsPullback
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      (E'.get ⟨j, hIndexLt7⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_restriction_is_pullback hbc T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
      (E'.get ⟨j, hIndexLt7⟩) hD
  have hSmooth31 : AlgebraicGeometry.Smooth
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD) :=
    hbc.smooth_snd_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hIndexLt7⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hIndexLt7⟩).subschemeι h
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD) :=
    surjective_of_pullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
      (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      hpb.flip
  have hq₀ : (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD) ≫ (boundaryProblemOfTop T j hj).structureMap2
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q := by
    have key : subschemeComapMap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
          = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q := by
      rw [← Category.assoc, subscheme_map_comm, Category.assoc, hq]
    exact key
  have hIdealComap3 : ((boundaryProblemOfTop T j hj).ideal).comap
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      = (identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E')).comap
          (E'.get ⟨j, hIndexLt7⟩).subschemeι := by
    rw [identity_comap_ideal_base_change T Y q h E']
    exact comap_subscheme_comap_map h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD (identityPullbackIdeal T)
  have hPullbackEq2 : ((boundaryProblemOfTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)
      = boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q) J
        ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)) hIdealComap3
  have hRestrictedBoundaryEq : ResolutionProblem.BoundaryEquiv
      (((boundaryProblemOfTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
          ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
          (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
            (E'.get ⟨j, hIndexLt7⟩) hD)).boundary)
      ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary) := by
    rw [ResolutionProblem.pullback_along_boundary]
    exact (boundary_equiv_subscheme_comap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD
      (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j))
      (List.take (E'.length - 1)
        ((identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
      (erased_boundary_equiv_comap T j hj Y q h E' hBoundaryEquiv hTakeEq2 hIndexLt7)).symm
  have hBCEqB : (((boundaryProblemOfTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)).Valid3 := by
    rw [hPullbackEq2]
    exact hAlgorithm.fibreStep ((T.pullbackAlong Y q h).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hZ'
  have hBCEqC : (((boundaryProblemOfTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)).dim < n := by
    rw [hPullbackEq2]
    exact lt_of_lt_of_le
      (hAlgorithm.restricted_boundary_dim_lt ((T.pullbackAlong Y q h).withBoundary E') hV' hcs' j hIndexLt7
        (identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E'))
        (identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E'))) hDimLe15
  have hDimStep2 := hL.dimStep (boundaryProblemOfTop T j hj)
    (hAlgorithm.fibreStep T hV hO hDiffPower2 j hj hDataZ)
    (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj (identityPullbackIdeal T) (identityPullbackBoundary T))
      hdim)
    (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
    (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
    hq₀ ((boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary) hRestrictedBoundaryEq hBCEqB hBCEqC
  exact sequence_base_change_of_heq _ _ (sequence_heq_of_input_eq L hPullbackEq2) hDimStep2

theorem modified_restriction_base_change (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) (n : ℕ)
    (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n)
    (hO : T.OrderBoundedByMult) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (hj : j < T.boundary.length) (hcs : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (hDimLe15 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length)
    (hcs' : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤)
    (hZ' : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
      (boundaryComponentIdeal T j hj).comap h) :
    IsSequencePullback
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h (E'.get ⟨j, hIndexLt7⟩)
        (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
      (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
      (L (boundaryProblemOfNonTop T j hj)).toBlowupSequence2 := by
  have hD : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2
  have hIdealNeTop : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 ≠ ⊤ := by
    rw [hZ']
    exact comap_ne_top_of_surjective hbc h (boundaryComponentIdeal T j hj) hDataZ
  have hpb : IsPullback
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD)
      (E'.get ⟨j, hIndexLt7⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_restriction_is_pullback hbc T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
      (E'.get ⟨j, hIndexLt7⟩) hD
  have hSmooth31 : AlgebraicGeometry.Smooth
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD) :=
    hbc.smooth_snd_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hIndexLt7⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hIndexLt7⟩).subschemeι h
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD) :=
    surjective_of_pullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
      (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD)
      hpb.flip
  have hq₀ : (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
        (E'.get ⟨j, hIndexLt7⟩) hD) ≫ (boundaryProblemOfNonTop T j hj).structureMap2
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q := by
    have key : subschemeComapMap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
          = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q := by
      rw [← Category.assoc, subscheme_map_comm, Category.assoc, hq]
    exact key
  have hIdealComap3 : ((boundaryProblemOfNonTop T j hj).ideal).comap
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)
      = (identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).comap
          (E'.get ⟨j, hIndexLt7⟩).subschemeι := by
    rw [hbc.baseChangeDim T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hZ']
    exact comap_subscheme_comap_map h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD (identityBlowupTransformIdeal T j hj)
  have hPullbackEq2 : ((boundaryProblemOfNonTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)
      = boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q) J
        ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)) hIdealComap3
  have hRestrictedBoundaryEq : ResolutionProblem.BoundaryEquiv
      (((boundaryProblemOfNonTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
          ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
          (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
            (E'.get ⟨j, hIndexLt7⟩) hD)).boundary)
      ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary) := by
    rw [ResolutionProblem.pullback_along_boundary]
    exact (boundary_equiv_subscheme_comap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD
      (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).eraseIdx j))
      (hbc.baseChangeSmooth T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hZ')).symm
  have hBCEqB : (((boundaryProblemOfNonTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)).Valid3 := by
    rw [hPullbackEq2]
    exact hAlgorithm.stageCondition ((T.pullbackAlong Y q h).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hIdealNeTop
  have hBCEqC : (((boundaryProblemOfNonTop T j hj).pullbackAlong (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary)).dim < n := by
    rw [hPullbackEq2]
    exact lt_of_lt_of_le
      (hAlgorithm.restricted_boundary_dim_lt ((T.pullbackAlong Y q h).withBoundary E') hV' hcs' j hIndexLt7
        (identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
        (identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)) hDimLe15
  have hDimStep2 := hL.dimStep (boundaryProblemOfNonTop T j hj)
    (hAlgorithm.stageCondition T hV hO hDiffPower2 j hj hDataZ)
    (lt_of_lt_of_le
      (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj))
      hdim)
    (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
    (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h (E'.get ⟨j, hIndexLt7⟩) hD)
    hq₀ ((boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).boundary) hRestrictedBoundaryEq hBCEqB hBCEqC
  exact sequence_base_change_of_heq _ _ (sequence_heq_of_input_eq L hPullbackEq2) hDimStep2

end BoundaryStepCompatibility

end SchemeGeometry

end
