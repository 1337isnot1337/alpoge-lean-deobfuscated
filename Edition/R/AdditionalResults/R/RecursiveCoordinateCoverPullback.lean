/- Reading edition
Combines terminal ideal and boundary pullback identities with smooth base change for
coefficient ideals to establish pullback compatibility of appended recursive resolutions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace SequencePullbackData

theorem smooth_comp {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X} (D : SequencePullbackData g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.structureMap2 i) (s.structureMap2 i) g :=
    isPullback_projection g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end SequencePullbackData

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_eq_of_index_eq (u : MarkedBlowupSequenceData p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem ideal_eq_of_index_eq (u : MarkedBlowupSequenceData p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem boundary_eq_of_index_eq (u : MarkedBlowupSequenceData p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end MarkedBlowupSequenceData

theorem IsSequencePullback.congr9 {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : BlowupSequence2 X'}
    {C₁ C₂ : BlowupSequence2 X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : IsSequencePullback φ B₁ C₁) : IsSequencePullback φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem SequencePullbackData.nonempty_congr2 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence2 X'} {s s' : BlowupSequence2 X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (SequencePullbackData g t s)) : Nonempty (SequencePullbackData g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace CoordinateCoverRecursion

@[reducible] noncomputable def pullbackProblem (S : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : ResolutionProblem.{u} :=
  S.pullbackAlong Y (g ≫ S.structureMap2) g

variable (S : ResolutionProblem.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
  (t : MarkedBlowupSequenceData (pullbackProblem S g).structureMap2 (pullbackProblem S g).ideal (pullbackProblem S g).mult
      (pullbackProblem S g).boundary)
  (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)

include D in
theorem pullback_length_eq : t.length = s.length :=
  D.length_eq

noncomputable def terminalPullbackMap : t.obj t.length ⟶ s.obj s.length :=
  D.finalMap

theorem terminal_pullback_map_eq : terminalPullbackMap S g s t D = D.finalMap := rfl

@[reducible] noncomputable def pullbackTerminalBoundary (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (terminalPullbackMap S g s t D))

private theorem eq_to_hom_comp_sequence_proj {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.obj2 n) h) ≫ s.structureMap2 b = s.structureMap2 a := by
  subst h
  simp

private theorem terminal_comp_sequence_proj {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X} (D : SequencePullbackData g t s) :
    D.finalMap ≫ s.structureMap2 s.length = t.structureMap2 t.length ≫ g := by
  have key := isPullback_projection g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [SequencePullbackData.finalMap_def, Category.assoc, eq_to_hom_comp_sequence_proj s D.length_eq]
  exact key.w

theorem terminal_pullback_map_comp_structure :
    terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2) =
      t.proj t.length ≫ (g ≫ S.structureMap2) := by
  have h2 : terminalPullbackMap S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [MarkedBlowupSequenceData.proj_eq_sequence_proj s s.length,
      MarkedBlowupSequenceData.proj_eq_sequence_proj t t.length]
    exact terminal_comp_sequence_proj D
  have h3 : (terminalPullbackMap S g s t D ≫ s.proj s.length) ≫ S.structureMap2
      = (t.proj t.length ≫ g) ≫ S.structureMap2 :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.structureMap2) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem terminal_map_comp_pullback_structure :
    terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2) =
      t.proj t.length ≫ (pullbackProblem S g).structureMap2 := by
  have h : g ≫ S.structureMap2 = (pullbackProblem S g).structureMap2 :=
    (ResolutionProblem.pullback_along_structure_map S Y (g ≫ S.structureMap2) g).symm
  refine (terminal_pullback_map_comp_structure S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem comap_eq_of_index_eq
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem terminal_ideal_eq_comap :
    t.ideal t.length = (s.ideal s.length).comap (terminalPullbackMap S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := MarkedBlowupSequenceData.ideal_eq_comap_of_divisibility (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toBlowupSequenceData) t D s.underlying_marked_admissible.factorization2 t.length le_rfl
  refine key.trans ?_
  rw [s.transform_eq_marked_ideal t.length hL.le]
  exact comap_eq_of_index_eq s.obj s.ideal hL _

private theorem boundary_comap_of_index_eq {baseField14 : Type u} [Field baseField14] {sourceScheme2 targetScheme3 : Scheme.{u}}
    {qq : sourceScheme2 ⟶ Spec (CommRingCat.of baseField14)} {gg : sourceScheme2 ⟶ targetScheme3} [AlgebraicGeometry.Flat gg]
    {II : targetScheme3.IdealSheafData} {mm : ℕ} {boundary7 : List targetScheme3.IdealSheafData} {sequence2 : BlowupSequenceData targetScheme3}
    (tt : MarkedBlowupSequenceData qq (II.comap gg) mm (boundary7.map fun A => A.comap gg))
    (hSeqPullback : SequencePullbackData gg tt.toPrincipalization2.toBlowupSequence2 sequence2.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ sequence2.length, AlgebraicGeometry.IsLocallyNoetherian (sequence2.obj i))
    (hStep67 : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (sequence2.boundaryList2 boundary7 j).map
        (fun A => A.comap (tt.stageComparison2 hSeqPullback i hi ≫ eqToHom (congrArg (fun n => sequence2.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.boundary_eq_map_comap_of_flat hSeqPullback hNoetherian5 hStep67 i hi

theorem terminal_boundary_eq_comap [AlgebraicGeometry.Flat g]
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (terminalPullbackMap S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := boundary_comap_of_index_eq (sequence2 := s.toBlowupSequenceData) (II := S.ideal) (mm := S.mult)
    (boundary7 := S.boundary) (gg := g) t D hStagesNoeth hStep67 t.length s.length le_rfl hlen
  rw [MarkedBlowupSequenceData.boundary_transform_eq_marked_boundary s s.length le_rfl] at key
  exact key

private theorem smooth_comp_eq_to_hom {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem smooth_terminal_component {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (D : SequencePullbackData g t s) : AlgebraicGeometry.Smooth D.finalMap := by
  rw [SequencePullbackData.finalMap_def]
  exact smooth_comp_eq_to_hom _ _ (SequencePullbackData.smooth_comp D t.length le_rfl)

theorem smooth_terminal_pullback_map [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (terminalPullbackMap S g s t D) := by
  rw [terminal_pullback_map_eq]
  exact smooth_terminal_component D

private theorem surjective_comp_eq_to_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem surjective_terminal_component {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (D : SequencePullbackData g t s) : AlgebraicGeometry.Surjective D.finalMap := by
  rw [SequencePullbackData.finalMap_def]
  exact surjective_comp_eq_to_hom _
    (surjective_stage_of_surjective_base g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem surjective_terminal_pullback_map [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (terminalPullbackMap S g s t D) := by
  rw [terminal_pullback_map_eq]
  exact surjective_terminal_component D

private theorem coefficient_ideal_congr (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @coefficientIdeal k _ _ X p hp I m = @coefficientIdeal k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem terminal_coefficient_ideal_comap [AlgebraicGeometry.Smooth g]
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullbackProblem S g).structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3) :
    (terminalCoefficientIdeal S s hFiniteType).comap (terminalPullbackMap S g s t D) = terminalCoefficientIdeal (pullbackProblem S g) t hLocallyFiniteType := by
  have hStructEq2 : terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2)
      = t.proj t.length ≫ (pullbackProblem S g).structureMap2 := terminal_map_comp_pullback_structure S g s t D
  have hIdealComap : t.ideal t.length = (s.ideal s.length).comap (terminalPullbackMap S g s t D) :=
    terminal_ideal_eq_comap S g s t D
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have h0 := hVc.smooth
    rwa [auxiliary_problem_structure_map2 S s hFiniteType extra keep] at h0
  have := hFiniteType
  have := hLocallyFiniteType
  have := smooth_terminal_pullback_map S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2)) := by
    rw [hStructEq2]
    exact hLocallyFiniteType
  rw [terminal_coefficient_ideal_eq, terminal_coefficient_ideal_eq,
    ← coefficientIdeal_comap_smooth S.base (s.proj s.length ≫ S.structureMap2) (terminalPullbackMap S g s t D)
      (s.ideal s.length) S.mult]
  exact coefficient_ideal_congr S.base hStructEq2 _ _ hIdealComap.symm
    (ResolutionProblem.pullback_along_mult S Y (g ≫ S.structureMap2) g).symm

theorem auxiliary_problem_pullback_boundary [AlgebraicGeometry.Smooth g]
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullbackProblem S g).structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3) :
    ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
          (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
          (terminalPullbackMap S g s t D)).withBoundary
        (@List.append (t.obj t.length).IdealSheafData (pullbackTerminalBoundary S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType (pullbackTerminalBoundary S g s t D extra) keep := by
  have hStructEq : terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2)
      = t.proj t.length ≫ (pullbackProblem S g).structureMap2 := terminal_map_comp_pullback_structure S g s t D
  have hInvComap : (terminalCoefficientIdeal S s hFiniteType).comap (terminalPullbackMap S g s t D) = terminalCoefficientIdeal (pullbackProblem S g) t hLocallyFiniteType :=
    terminal_coefficient_ideal_comap S g s t D hFiniteType hLocallyFiniteType extra keep hVc
  simp only [CoordinateCoverResolutionEquations.auxiliaryProblem, ResolutionProblem.pullbackAlong, ResolutionProblem.withBoundary]
  congr 1

private theorem map_comap_append_drop {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E tailList : List X₂.IdealSheafData) (extraBoundary : List X₁.IdealSheafData) (n : ℕ)
    (h : extraBoundary = tailList.map (fun A' => A'.comap f)) :
    List.map (fun ideal5 : X₂.IdealSheafData => ideal5.comap f) (E ++ tailList.drop n)
      = List.map (fun ideal5 : X₂.IdealSheafData => ideal5.comap f) E ++ extraBoundary.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem sequence_pullback_of_boundary_prefix {P : ℕ → Prop} {index11 : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundaryPrefixCompatibility P index11 A B) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : P T.dim)
    (hO : T.OrderBoundedByMult)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2) (hD : T.DifferentialPowerCondition hft)
    (hIndexLt8 : index11 < T.boundary.length)
    (pullbackScheme2 : Scheme.{u}) (q : pullbackScheme2 ⟶ Spec (CommRingCat.of T.base)) (h : pullbackScheme2 ⟶ T.scheme)
    (hSmooth31 : AlgebraicGeometry.Smooth h) (hSurjective5 : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.structureMap2 = q) (E' : List pullbackScheme2.IdealSheafData)
    (hbe : ResolutionProblem.BoundaryEquiv (T.pullbackAlong pullbackScheme2 q h).boundary E')
    (hTakeSucc : List.take (index11 + 1) E' = List.take (index11 + 1) (T.pullbackAlong pullbackScheme2 q h).boundary)
    (hV2 : ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').Valid3)
    (hP2 : P ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').dim)
    (hOrderBounded5 : ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').OrderBoundedByMult)
    (hLFT : AlgebraicGeometry.LocallyOfFiniteType
      ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').structureMap2)
    (hProperty3 : ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').DifferentialPowerCondition hLFT)
    (hDimensionSpec : index11 < ((T.pullbackAlong pullbackScheme2 q h).withBoundary E').boundary.length) :
    IsSequencePullback h (A ((T.pullbackAlong pullbackScheme2 q h).withBoundary E')).toBlowupSequence2
      (A T).toBlowupSequence2 := by
  have := hSmooth31
  have := hSurjective5
  exact hspec.dimStep T hV hP hO hD hIndexLt8 pullbackScheme2 q h hq E' hbe hTakeSucc hV2 hP2 hOrderBounded5 hProperty3 hDimensionSpec

theorem append_recursive_pullback_data [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u}) (j : ℕ)
    (hspec : BoundaryPrefixCompatibility P j (A j) B)
    (rc : (S' : ResolutionProblem.{u}) → S'.dim ≤ T.dim → ℕ → S'.Resolution3)
    (hrc : ∀ (S' : ResolutionProblem.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullbackProblem S g).structureMap2))
    (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (pullbackProblem S g).Valid3)
    (hOrderBound11 : ∀ x : ↥(pullbackProblem S g).scheme,
      orderAt (pullbackProblem S g).ideal x ≤ (((pullbackProblem S g).mult : ℕ) : ℕ∞))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).dim ≤ T.dim)
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ ideal5 ∈ (s.boundary s.length).take keep,
      orderLocus (s.ideal s.length) S.mult ∩ (ideal5.support : Set ↥(s.obj s.length)) = ∅)
    (hDimLe17 : (CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep).dim ≤ T.dim)
    (hP' : P (CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep).dim)
    (hTransformedSpec : (CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep).Valid3)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap)
      ((t.boundary t.length).drop keep)).length)
    (hDisjointLocus : ∀ ideal5 ∈ (t.boundary t.length).take keep,
      orderLocus (t.ideal t.length) (pullbackProblem S g).mult ∩
        (ideal5.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (SequencePullbackData g
      (CoordinateCoverResolution.appendRecursiveResolution hinv T rc (pullbackProblem S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap)
        keep j).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep j).toPrincipalization2.toBlowupSequence2) := by
  have hSmooth31 : AlgebraicGeometry.Smooth (terminalPullbackMap S g s t D) := smooth_terminal_pullback_map S g s t D
  have hSurjective5 : AlgebraicGeometry.Surjective (terminalPullbackMap S g s t D) := surjective_terminal_pullback_map S g s t D
  have hMultEq : (pullbackProblem S g).mult = S.mult :=
    ResolutionProblem.pullback_along_mult S Y (g ≫ S.structureMap2) g
  have hm' : 1 ≤ (pullbackProblem S g).mult := le_of_le_of_eq hm hMultEq.symm
  have hb1 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have hPullbackAux2 : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
        (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
        (terminalPullbackMap S g s t D)).boundary
      = pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (ResolutionProblem.pullback_along_boundary (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)
        (t.obj t.length)
        (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
        (terminalPullbackMap S g s t D)).trans ?_
    exact map_comap_append_drop (terminalPullbackMap S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (terminal_boundary_eq_comap S g s t D hStagesNoeth hStep67)
  have hbe : ResolutionProblem.BoundaryEquiv
      ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
        (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
        (terminalPullbackMap S g s t D)).boundary
      (pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → ResolutionProblem.BoundaryEquiv L L' := by
      rintro L L' rfl
      exact ResolutionProblem.BoundaryEquiv.refl2 L
    exact hrefl _ _ hPullbackAux2
  have hTakeSucc : List.take (j + 1) (pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
            (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
            (terminalPullbackMap S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) hPullbackAux2.symm
  have hPullbackAux : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
        (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
        (terminalPullbackMap S g s t D)).withBoundary
        (pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep)
      = CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep :=
    auxiliary_problem_pullback_boundary S g s t D hFiniteType hLocallyFiniteType extra keep hVc
  have hAuxOrderBound : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).OrderBoundedByMult :=
    auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hFiniteType extra keep hVc
  have hD1 := auxiliary_problem_differential_power hCoverCenter S hV hm hO s hFiniteType extra keep hVc
  have hjBoundary : j < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have hSpec := auxiliary_problem_order_bounded hCoverCenter (pullbackProblem S g) hV' hm' hOrderBound11 t hLocallyFiniteType
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep hTransformedSpec
  have hTransformSpec3 := auxiliary_problem_differential_power hCoverCenter (pullbackProblem S g) hV' hm' hOrderBound11 t hLocallyFiniteType
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep hTransformedSpec
  have hTerminal : ∀ T' : ResolutionProblem.{u},
      T' = CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep →
      T'.Valid3 ∧ P T'.dim ∧ T'.OrderBoundedByMult ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.structureMap2, T'.DifferentialPowerCondition hft := by
    rintro T' rfl
    exact ⟨hTransformedSpec, hP', hSpec, hj', fun _ => hTransformSpec3⟩
  obtain ⟨hV2, hP2, hOrderBounded5, hDimensionSpec, hProperty3⟩ := hTerminal _ hPullbackAux
  have h0 := sequence_pullback_of_boundary_prefix hspec (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)
      hVc hP hAuxOrderBound _ hD1 hjBoundary (t.obj t.length)
      (terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
      (terminalPullbackMap S g s t D) hSmooth31 hSurjective5 rfl
      (pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep) hbe hTakeSucc
      hV2 hP2 hOrderBounded5 hV2.locallyOfFiniteType (hProperty3 hV2.locallyOfFiniteType) hDimensionSpec
  have hDescend : IsSequencePullback (terminalPullbackMap S g s t D)
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem (pullbackProblem S g) t hLocallyFiniteType
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep)).toBlowupSequence2
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)).toBlowupSequence2 :=
    IsSequencePullback.congr9 (eq_of_heq ((A j).tower_heq_of_eq hPullbackAux)) rfl h0
  obtain ⟨hSequenceSpec3, hCompatible, -⟩ := append_recursive_of_compatible hCoverCenter hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep hFiniteType hdim hP hVc hj hsep
  obtain ⟨appended, hCompatSpec, -⟩ := append_recursive_of_compatible hCoverCenter hinv T P A B j hspec rc hrc (pullbackProblem S g)
    hV' hm' hOrderBound11 t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap) keep
    hLocallyFiniteType hDimLe17 hP' hTransformedSpec hj' hDisjointLocus
  rw [hCompatible, hCompatSpec]
  refine ⟨(MarkedBlowupSequenceData.append_is_sequence_pullback g s _ t _ hinv D ?_).pullbackDataOfLevels⟩
  exact (IsSequencePullback.congr9
    (BlowupSequenceData.toMarked_toPrincipalization_eq _ _ _ _ _ appended).symm
    (BlowupSequenceData.toMarked_toPrincipalization_eq _ _ _ _ _ hSequenceSpec3).symm
    ((hDescend.of_source_iso (BlowupSequenceData.to_of_blowup_sequence_iso _).symm).of_target_iso
      (BlowupSequenceData.to_of_blowup_sequence_iso _).symm)).pullbackDataOfLevels

end CoordinateCoverRecursion

end SchemeGeometry

end
