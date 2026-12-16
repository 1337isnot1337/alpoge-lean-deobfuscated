/- Reading edition
The proof specializes an imported result on two abelian varieties to the same variety in
both arguments and extracts the bounds on CM-fixed geometric torsion and rational torsion.
It transports these bounds to the public representation and combines them with the CM
field properties.
-/

import Statements.TorsionConjecture
import P.AdditionalResults.A.AbelianVarietyBoundAssembly

namespace TorsionConjectureProof

open Module

theorem definitions_eq :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.NumberFieldHeights4.Algebraic2 ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.NumberFieldHeights4.Ground2 ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.NumberFieldHeights4.specMap2 ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.TorsionPoints2.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.TorsionPoints2.IsCM2 ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.TorsionPoints2.CMFieldProperties2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def toImportedAbelianVariety {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.NumberFieldHeights4.AbelianVariety2 F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def ofImportedAbelianVariety {F : Type} [Field F] (A : _root_.NumberFieldHeights4.AbelianVariety2 F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, ofImportedAbelianVariety (toImportedAbelianVariety A) = A) ∧
      ∀ A : _root_.NumberFieldHeights4.AbelianVariety2 F, toImportedAbelianVariety (ofImportedAbelianVariety A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.NumberFieldHeights4.Ground2) [NumberField K] (A : _root_.NumberFieldHeights4.AbelianVariety2 K),
  finrank ℚ K ≤ d → A.dim2 ≤ g → _root_.TorsionPoints2.importedTorsionCM (_root_.TorsionPoints2.bound g d) A

theorem torsionIffImportedClause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (ofImportedAbelianVariety A), fun h g d K _ A => h g d K (toImportedAbelianVariety A)⟩

theorem torsionClauseOfTwoVarietyResult (h : _root_.TorsionPoints2.importedTwoVarietyStatement) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @TorsionPoints2.cmFieldPropertiesProof)) :=
  and_congr torsionIffImportedClause Iff.rfl

theorem published_result : TorsionConjecture.Statement :=
  iff.2 ⟨torsionClauseOfTwoVarietyResult TorsionPoints2.twoVarietyResultProof, TorsionPoints2.cmFieldPropertiesProof⟩

end TorsionConjectureProof
