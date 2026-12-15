import Statements.TorsionConjecture
import P.AdditionalResults.A.AbelianVarietyBoundAssembly

/-!
The proof specializes an imported result on two abelian varieties to the same variety in
both arguments and extracts the bounds on CM-fixed geometric torsion and rational
torsion. It transports these bounds to the public representation and combines them with
the CM field properties.

Source · project-01 · Statements.TorsionConjectureProved · lines 1–47
-/

namespace ReadingEdition.TorsionConjectureAdapter

open NumberFieldHeights4 renaming
  Algebraic2 → importedAlgebraic,
  Ground2 → ImportedGround,
  specMap2 → importedSpecMap,
  AbelianVariety2 → ImportedAbelianVariety
open TorsionPoints2 (importedTorsionCM importedTwoVarietyStatement cmFieldPropertiesProof twoVarietyResultProof)
open TorsionPoints2 renaming
  bound → importedTorsionBound,
  IsCM2 → importedIsCM,
  CMFieldProperties2 → importedCMFieldProperties

namespace TorsionConjectureProof

open Module

-- Verify that the ground fields, torsion bound, and CM predicates have the same
-- definitions in both formulations.
theorem torsionDefinitionsAgree :
    @TorsionConjecture.AbelianSetting.Algebraic = @importedAlgebraic ∧
    @TorsionConjecture.AbelianSetting.Ground = @ImportedGround ∧
    @TorsionConjecture.AbelianSetting.specMap = @importedSpecMap ∧
    @TorsionConjecture.TorsionPoints.bound = @importedTorsionBound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @importedIsCM ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @importedCMFieldProperties :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Preserve the group object, properness, and geometric integrality when passing to the
-- imported variety.
noncomputable def toImportedAbelianVariety {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : ImportedAbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

-- The reverse conversion restores the public abelian variety structure from the same
-- data.
noncomputable def toPublicAbelianVariety {F : Type} [Field F] (A : ImportedAbelianVariety F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

-- Each round trip recovers the original variety by definitional equality.
theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, toPublicAbelianVariety (toImportedAbelianVariety A) = A) ∧
      ∀ A : ImportedAbelianVariety F, toImportedAbelianVariety (toPublicAbelianVariety A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Express the desired torsion bound using the imported variety and its dimension.
def Clause : Prop := ∀ g d (K : ImportedGround) [NumberField K] (A : ImportedAbelianVariety K),
  finrank ℚ K ≤ d → A.dim2 ≤ g → importedTorsionCM (importedTorsionBound g d) A

-- Convert the variety argument in each direction while retaining the degree and
-- dimension bounds.
theorem torsionIffImportedClause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (toPublicAbelianVariety A), fun h g d K _ A => h g d K (toImportedAbelianVariety A)⟩

-- The stronger result yields the required single-variety assertion by taking both
-- varieties equal.
theorem torsionClauseOfTwoVarietyResult (h : importedTwoVarietyStatement) : Clause :=
  -- Reuse the dimension bound twice and project the conjunct containing the two torsion
  -- estimates.
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

-- The CM field assertion already agrees definitionally, so only the torsion clause
-- needs transport.
theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @cmFieldPropertiesProof)) :=
  and_congr torsionIffImportedClause Iff.rfl

-- Combine the specialized torsion estimate with the independent proof of the CM field
-- properties.
theorem proveTorsionConjecture : TorsionConjecture.Statement :=
  iff.2 ⟨torsionClauseOfTwoVarietyResult twoVarietyResultProof, cmFieldPropertiesProof⟩

end TorsionConjectureProof

end ReadingEdition.TorsionConjectureAdapter
