import P.Siegel.A.AbstractAtypicalIntersectionFramework

/-!
# A finite atypical cover from finitely many optimal subvarieties

An atypical component `W` of `V ∩ T` has defect at most
`dim T - dim W`, which is strictly below `dim S - dim V` for the
fixed special ambient set `S`. Two steps turn that inequality into a cover.

1. Enlarge `W` within `V` at no higher defect, taking a subvariety `U`
   of greatest possible dimension. It is optimal: a strictly larger
   counterexample to optimality would still have admissible defect, but
   would have greater dimension.
2. Let `T'` be the least special superset of `U`. It lies in `S`, and
   the defect of `U` is exactly `dim T' - dim U`. If `U` were properly
   contained in a subvariety of `V ∩ T'`, the same special superset would
   give the larger subvariety strictly smaller defect, contradicting
   optimality. Thus `U` is a component, and the original strict defect
   inequality makes it atypical.

Consequently the finite family of optimal subvarieties that are themselves
atypical covers every atypical component by containment. The result does
not say the set of all atypical components is finite. It assumes finiteness
of optimal subvarieties and the stated dimension and special-closure inputs.

Source: P.M41482, lines 9–74, in project-zilber-pink and project-01; exact
archive links are in the README. The unchanged theorem type is
`Siegel2.F.hNPos4 → Siegel2.F.ApproximateQuadraticFormPrinciple`.
The reversible draft is
`Edition/P/Siegel/S/SpecialDefectPrinciple.lean`.
-/

set_option autoImplicit false

namespace SpecialDefectTeaching

open Siegel2.F

variable {A : Type} {X : Set A} {forms : Set (A → ℂ)} {Special : Set A → Prop}

-- Project zilber-pink · P.M41482 · lines 9–14 · adapted
/-- Any special superset gives an upper bound on the defect. -/
private theorem defectLeOfSpecialSuperset {W T : Set A}
    (specialT : Special T) (contained : W ⊆ T) :
    sectionMassDefect X forms Special W ≤ (dim X forms T : ℤ) - dim X forms W := by
  unfold sectionMassDefect
  have leastDimensionLe :
      sInf {n | ∃ Z, Special Z ∧ W ⊆ Z ∧ dim X forms Z = n} ≤ dim X forms T :=
    Nat.sInf_le ⟨T, specialT, contained, rfl⟩
  omega

-- Project zilber-pink · P.M41482 · lines 16–32 · adapted
/-- The least special superset realizes the infimum in the defect definition. -/
private theorem leastSpecialSupersetRealizesDefect
    (dimMono : ∀ W W', W ⊆ W' → dim X forms W ≤ dim X forms W')
    (leastSpecial : ∀ W, Subvariety2 X forms W →
      ∃ T, IsLeast {Z | Special Z ∧ W ⊆ Z} T)
    {W : Set A} (subvarietyW : Subvariety2 X forms W) :
    ∃ T, Special T ∧ W ⊆ T ∧ (∀ T', Special T' → W ⊆ T' → T ⊆ T') ∧
      sectionMassDefect X forms Special W = (dim X forms T : ℤ) - dim X forms W := by
  obtain ⟨T, ⟨specialT, contained⟩, least⟩ := leastSpecial W subvarietyW
  refine ⟨T, specialT, contained, fun T' specialT' containedT' => least ⟨specialT', containedT'⟩, ?_⟩
  unfold sectionMassDefect
  let dimensions : Set ℕ := {n | ∃ Z, Special Z ∧ W ⊆ Z ∧ dim X forms Z = n}
  have tDimension : dim X forms T ∈ dimensions := ⟨T, specialT, contained, rfl⟩
  have attained : sInf dimensions ∈ dimensions := Nat.sInf_mem ⟨_, tDimension⟩
  obtain ⟨Z, specialZ, containedZ, dimZ⟩ := attained
  have dimTLeInf : dim X forms T ≤ sInf dimensions :=
    (dimMono T Z (least ⟨specialZ, containedZ⟩)).trans dimZ.le
  change ((sInf dimensions : ℕ) : ℤ) - dim X forms W = (dim X forms T : ℤ) - dim X forms W
  rw [le_antisymm (Nat.sInf_le tDimension) dimTLeInf]

-- Project zilber-pink · P.M41482 · lines 48–62 · adapted
/-- Greater dimension breaks ties between subvarieties of bounded defect.
There is a largest admissible dimension because it is bounded by `dim V`. -/
private theorem existsOptimalEnlargement
    (dimMono : ∀ Y Z, Y ⊆ Z → dim X forms Y ≤ dim X forms Z)
    (dimStrict : ∀ Y Z, Subvariety2 X forms Y → Subvariety2 X forms Z →
      Y ⊂ Z → dim X forms Y < dim X forms Z)
    {V W : Set A} (subvarietyW : Subvariety2 X forms W) (wInV : W ⊆ V) :
    ∃ U, Optimal2 X forms Special V U ∧ W ⊆ U ∧
      sectionMassDefect X forms Special U ≤ sectionMassDefect X forms Special W := by
  let admissible (Y : Set A) : Prop := Subvariety2 X forms Y ∧ W ⊆ Y ∧ Y ⊆ V ∧
    sectionMassDefect X forms Special Y ≤ sectionMassDefect X forms Special W
  let dimensions : Set ℕ := {n | ∃ Y, admissible Y ∧ dim X forms Y = n}
  have nonempty : dimensions.Nonempty :=
    ⟨_, W, ⟨subvarietyW, subset_rfl, wInV, le_rfl⟩, rfl⟩
  have bounded : BddAbove dimensions := ⟨dim X forms V, by
    rintro _ ⟨Y, ⟨_, _, yInV, _⟩, rfl⟩
    exact dimMono Y V yInV⟩
  have greatestAttained : sSup dimensions ∈ dimensions := Nat.sSup_mem nonempty bounded
  obtain ⟨U, ⟨subvarietyU, wInU, uInV, defectNotHigher⟩, dimU⟩ := greatestAttained
  refine ⟨U, ⟨subvarietyU, uInV, ?_⟩, wInU, defectNotHigher⟩
  intro Y subvarietyY uProperInY yInV
  by_contra notHigher
  have defectYLeDefectU : sectionMassDefect X forms Special Y ≤ sectionMassDefect X forms Special U :=
    le_of_not_gt notHigher
  have yAdmissible : dim X forms Y ∈ dimensions :=
    ⟨Y, ⟨subvarietyY, wInU.trans uProperInY.subset, yInV, defectYLeDefectU.trans defectNotHigher⟩, rfl⟩
  have dimYLeDimU : dim X forms Y ≤ dim X forms U := by
    rw [dimU]
    exact le_csSup bounded yAdmissible
  exact (not_lt_of_ge dimYLeDimU) (dimStrict U Y subvarietyU subvarietyY uProperInY)

-- Project zilber-pink · P.M41482 · lines 63–74 · adapted
/-- An optimal subvariety cannot be enlarged inside its own special closure
without decreasing the defect, so it is a component of that intersection. -/
private theorem optimalOfSmallDefectIsAtypical
    (dimMono : ∀ Y Z, Y ⊆ Z → dim X forms Y ≤ dim X forms Z)
    (dimStrict : ∀ Y Z, Subvariety2 X forms Y → Subvariety2 X forms Z →
      Y ⊂ Z → dim X forms Y < dim X forms Z)
    (specialClosure : hasSpecialClosure X forms Special)
    {S V U : Set A} (specialS : Special S) (vInS : V ⊆ S)
    (optimalU : Optimal2 X forms Special V U)
    (defectSmall : sectionMassDefect X forms Special U < (dim X forms S : ℤ) - dim X forms V) :
    Atypical2 X forms Special S V U := by
  obtain ⟨subvarietyU, uInV, defectIncreases⟩ := optimalU
  obtain ⟨T, specialT, uInT, leastT, defectU⟩ :=
    leastSpecialSupersetRealizesDefect dimMono specialClosure.2 subvarietyU
  have tInS : T ⊆ S := leastT S specialS (uInV.trans vInS)
  refine ⟨T, specialT, tInS, ⟨⟨subvarietyU, Set.subset_inter uInV uInT⟩, ?_⟩, ?_⟩
  · rintro Y ⟨subvarietyY, yInIntersection⟩ uInY
    by_contra yNotInU
    have uProperInY : U ⊂ Y := ⟨uInY, yNotInU⟩
    have largerDefect :=
      defectIncreases Y subvarietyY uProperInY (yInIntersection.trans Set.inter_subset_left)
    -- Both U and Y lie in T. A bigger dimension leaves a smaller defect.
    have defectY := defectLeOfSpecialSuperset (X := X) (forms := forms) specialT
      (yInIntersection.trans Set.inter_subset_right)
    have dimensionIncreases := dimStrict U Y subvarietyU subvarietyY uProperInY
    have defectDecreases : sectionMassDefect X forms Special Y < sectionMassDefect X forms Special U := by
      omega
    exact (not_lt_of_ge defectDecreases.le) largerDefect
  · omega

-- Project zilber-pink · P.M41482 · lines 34–74 · adapted
/-- Take the optimal atypical subvarieties as the finite covering family. -/
theorem finiteAtypicalCoverOfFiniteOptimal : hNPos4 → ApproximateQuadraticFormPrinciple := by
  intro dimensions A X forms Special noetherian specialClosure finiteOptimal S V specialS subvarietyV vInS
  obtain ⟨_, _, _, dimMono, dimensionPrinciple⟩ := dimensions A X forms noetherian
  have dimStrict (W W' : Set A) (subvarietyW : Subvariety2 X forms W)
      (subvarietyW' : Subvariety2 X forms W') (proper : W ⊂ W') :
      dim X forms W < dim X forms W' :=
    (dimensionPrinciple W subvarietyW).2 W' subvarietyW' proper
  let cover : Set (Set A) := {U | Optimal2 X forms Special V U ∧ Atypical2 X forms Special S V U}
  have coverFinite : cover.Finite := (finiteOptimal V subvarietyV).subset fun _ member => member.1
  refine ⟨cover, coverFinite, fun _ member => member.2, ?_⟩
  intro W atypicalW
  obtain ⟨T, specialT, _, componentW, exceedsExpectedDimension⟩ := atypicalW
  have subvarietyW := componentW.prop.1
  have wInV : W ⊆ V := componentW.prop.2.trans Set.inter_subset_left
  have wInT : W ⊆ T := componentW.prop.2.trans Set.inter_subset_right
  have defectSmall : sectionMassDefect X forms Special W < (dim X forms S : ℤ) - dim X forms V := by
    calc
      _ ≤ (dim X forms T : ℤ) - dim X forms W := defectLeOfSpecialSuperset specialT wInT
      _ < _ := by omega
  obtain ⟨U, optimalU, wInU, defectNotHigher⟩ :=
    existsOptimalEnlargement (Special := Special) dimMono dimStrict subvarietyW wInV
  have atypicalU := optimalOfSmallDefectIsAtypical dimMono dimStrict specialClosure specialS vInS
    optimalU (defectNotHigher.trans_lt defectSmall)
  exact ⟨U, ⟨optimalU, atypicalU⟩, wInU⟩

end SpecialDefectTeaching
