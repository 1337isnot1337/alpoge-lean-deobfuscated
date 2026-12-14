import Statements.SzpiroConjectureSharp
import P.M04824

/-!
The argument identifies the public and imported sets of possible conductor exponents by
matching Kodaira symbols in both directions. Equality of the resulting conductors and
explicit constants then transfers the simultaneous bounds on Weierstrass invariants,
Faltings height and the Tamagawa product.

Source · project-10 · Statements.SzpiroConjectureSharpProvedQ · lines 1–92
-/

namespace ReadingEdition.SzpiroConjectureSharpQAdapter

open w351061 renaming
  w719260 → importedTower
open w387988.w007212 renaming
  w022120 → ImportedHasCoefficientOrders,
  w233671 → ImportedHasCuspAtOrigin,
  w416330 → importedCubicDisc,
  w213565 → ImportedHasStarOrders,
  w195938 → ImportedSatisfiesStarCondition,
  w990196 → ImportedIsModelOf,
  w125112 → importedOggValues,
  w171622 → importedConductorExponent,
  v579723 → importedConductor
open w387988 renaming
  w526547 → importedTwoCubic,
  w019722 → importedCurveArea,
  w217776 → importedFaltingsHeightInt,
  w311478 → importedNonsingularPoints,
  w111975 → importedLocalIndex,
  w283458 → importedTamagawaProduct,
  w588313 → ImportedIsGloballyMinimal,
  w707298 → importedSizeRoot
open w439130.w363232 renaming
  w704592 → importedIntegerConstant
open w387988.w007212.w594332 renaming
  w316087 → importedTypeI,
  w795114 → importedTypeII,
  w832021 → importedTypeIII,
  w312668 → importedTypeIV,
  w401001 → importedTypeIStar,
  w164508 → importedTypeIVStar,
  w254273 → importedTypeIIIStar,
  w977806 → importedTypeIIStar
open w439130.v850939.v215566 renaming
  w066376 → importedSharpSzpiroOverRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SharpSzpiroRationalProof.tower_eq : @SzpiroConjectureSharp.AbcStatement.tower = @importedTower := rfl

-- The coefficient conditions and the relation between a curve and its integral model
-- agree definitionally.
theorem SharpSzpiroRationalProof.tateModelDefinitions_eq :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @ImportedHasCoefficientOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @ImportedHasCuspAtOrigin ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @importedCubicDisc ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @ImportedHasStarOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @ImportedSatisfiesStarCondition ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @ImportedIsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SharpSzpiroRationalProof.twoCubic_eq : @SzpiroConjectureSharp.Corollaries.twoCubic = @importedTwoCubic := rfl

theorem SharpSzpiroRationalProof.curveArea_eq : @SzpiroConjectureSharp.Corollaries.curveArea = @importedCurveArea := rfl

theorem SharpSzpiroRationalProof.faltingsHeightInt_eq : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @importedFaltingsHeightInt := rfl

theorem SharpSzpiroRationalProof.nonsingularPoints_eq : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @importedNonsingularPoints := rfl

theorem SharpSzpiroRationalProof.localIndex_eq : @SzpiroConjectureSharp.Corollaries.localIndex = @importedLocalIndex := rfl

theorem SharpSzpiroRationalProof.tamagawaProduct_eq : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @importedTamagawaProduct := rfl

theorem SharpSzpiroRationalProof.isGloballyMinimal_eq : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @ImportedIsGloballyMinimal := rfl

theorem SharpSzpiroRationalProof.sizeRoot_eq : @SzpiroConjectureSharp.Corollaries.sizeRoot = @importedSizeRoot := rfl

theorem SharpSzpiroRationalProof.integerConstant_eq : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @importedIntegerConstant := by
  -- Comparing the constants at each index exposes the tower function appearing in both
  -- formulas.
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant importedIntegerConstant
  rw [SharpSzpiroRationalProof.tower_eq]

theorem SharpSzpiroRationalProof.oggValues_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @importedOggValues := by
  funext p _ E
  -- Set extensionality reduces equality of the Ogg value sets to equivalence of the
  -- witnesses for each candidate exponent.
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    -- Matching each Kodaira symbol preserves the integral model, its Tate form conditions
    -- and the component count equation.
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, importedTypeI n, h1, h2, h3⟩
    · exact ⟨W, importedTypeII, h1, h2, h3⟩
    · exact ⟨W, importedTypeIII, h1, h2, h3⟩
    · exact ⟨W, importedTypeIV, h1, h2, h3⟩
    -- The zero and positive indices of type I star have different Tate form conditions.
    · cases n with
      | zero => exact ⟨W, importedTypeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, importedTypeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, importedTypeIVStar, h1, h2, h3⟩
    · exact ⟨W, importedTypeIIIStar, h1, h2, h3⟩
    · exact ⟨W, importedTypeIIStar, h1, h2, h3⟩
  -- The reverse inclusion reconstructs a public Kodaira symbol from each imported
  -- witness.
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    -- Splitting the star index again makes the corresponding Tate form conditions reduce in
    -- the reverse direction.
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SharpSzpiroRationalProof.conductorExponent_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @importedConductorExponent := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent importedConductorExponent
  -- Equal sets of Ogg values have equal infima and hence give the same local conductor
  -- exponent.
  rw [SharpSzpiroRationalProof.oggValues_eq]

theorem SharpSzpiroRationalProof.conductor_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @importedConductor := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor importedConductor
  -- Equality of the local exponents identifies the prime powers in the global conductor
  -- product.
  first
    | (rw [SharpSzpiroRationalProof.conductorExponent_eq]; done)
    | (rw [SharpSzpiroRationalProof.conductorExponent_eq]; rfl)

theorem SharpSzpiroRationalProof.overRationals_eq_imported : SzpiroConjectureSharp.OverRationals =
    (type_of% @importedSharpSzpiroOverRationals) := by
  unfold SzpiroConjectureSharp.OverRationals
  -- Rewriting the conductor, explicit constant and remaining curve invariants aligns all
  -- three bounds with the imported theorem.
  first
    | (rw [SharpSzpiroRationalProof.conductor_eq, SharpSzpiroRationalProof.integerConstant_eq, SharpSzpiroRationalProof.sizeRoot_eq, SharpSzpiroRationalProof.isGloballyMinimal_eq,
        SharpSzpiroRationalProof.faltingsHeightInt_eq, SharpSzpiroRationalProof.tamagawaProduct_eq]; done)
    | (rw [SharpSzpiroRationalProof.conductor_eq, SharpSzpiroRationalProof.integerConstant_eq, SharpSzpiroRationalProof.sizeRoot_eq, SharpSzpiroRationalProof.isGloballyMinimal_eq,
        SharpSzpiroRationalProof.faltingsHeightInt_eq, SharpSzpiroRationalProof.tamagawaProduct_eq]; rfl)

-- Transport the imported proof across the equality of propositions to obtain the public
-- rational statement.
theorem SharpSzpiroRationalProof.sharpSzpiroOverRationals : SzpiroConjectureSharp.OverRationals :=
  SharpSzpiroRationalProof.overRationals_eq_imported.mpr @importedSharpSzpiroOverRationals

end ReadingEdition.SzpiroConjectureSharpQAdapter
