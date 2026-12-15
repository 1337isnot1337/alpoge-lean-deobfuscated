import Statements.SzpiroConjecture
import P.Arithmetic.E.ExplicitWeierstrassConductorBounds

/-!
The proof identifies the public and imported conductors by matching Kodaira symbols and
showing that they yield the same sets of Ogg values. It then identifies the explicit
constants and extracts the rational Szpiro inequality from the first conjunct of the
imported result.

Source · project-10 · Statements.SzpiroConjectureProvedB · lines 1–78
-/

namespace ReadingEdition.SzpiroConjectureBAdapter

open StatementData renaming
  expTower → importedTower
open ArithmeticResults.ConductorCount2 (importedOggValues importedConductorExponent importedConductor)
open ArithmeticResults.ConductorCount2 renaming
  HasCoefficientOrders2 → importedHasCoefficientOrders,
  HasCuspAtOrigin2 → importedHasCuspAtOrigin,
  cubicDisc2 → importedCubicDisc,
  HasStarOrders2 → importedHasStarOrders,
  SatisfiesStarCondition2 → importedSatisfiesStarCondition,
  IsModelOf2 → importedIsModelOf
open ArithmeticResults (importedSizeRoot)
open ArithmeticResults renaming
  ImportedIsGloballyMinimal → importedIsGloballyMinimal
open ArithmeticCore.ImportedConstants (importedIntegerConstant)
open ArithmeticResults.ConductorCount2.KodairaSymbol2 (importedTypeI importedTypeII importedTypeIII)
open ArithmeticResults.ConductorCount2.KodairaSymbol2 (importedTypeIV importedTypeIStar importedTypeIVStar)
open ArithmeticResults.ConductorCount2.KodairaSymbol2 (importedTypeIIIStar importedTypeIIStar)
open ArithmeticCore.EllipticCurves.ConductorBounds (importedRationalSzpiroBounds)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroRationalProof.tower_eq_imported : @SzpiroConjecture.AbcStatement.tower = @importedTower := rfl

-- The auxiliary conditions defining Tate forms and integral models agree by
-- definitional equality.
theorem SzpiroRationalProof.tateFormDefinitions_eq_imported :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @importedHasCoefficientOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @importedHasCuspAtOrigin ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @importedCubicDisc ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @importedHasStarOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @importedSatisfiesStarCondition ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @importedIsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroRationalProof.globalMinimality_eq_imported : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @importedIsGloballyMinimal := rfl

theorem SzpiroRationalProof.sizeRoot_eq_imported : @SzpiroConjecture.Corollaries.sizeRoot = @importedSizeRoot := rfl

theorem SzpiroRationalProof.integerConstant_eq_imported : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @importedIntegerConstant := by
  -- Compare the explicit constants pointwise so that the equality of the tower functions
  -- can be applied.
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant importedIntegerConstant
  rw [SzpiroRationalProof.tower_eq_imported]

theorem SzpiroRationalProof.oggValues_eq_imported : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @importedOggValues := by
  funext p _ E
  -- Set extensionality reduces equality of Ogg values to equivalence of membership for
  -- each candidate exponent.
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    -- Translate each public Kodaira symbol to its imported counterpart while retaining the
    -- model and its valuation equation.
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, importedTypeI n, h1, h2, h3⟩
    · exact ⟨W, importedTypeII, h1, h2, h3⟩
    · exact ⟨W, importedTypeIII, h1, h2, h3⟩
    · exact ⟨W, importedTypeIV, h1, h2, h3⟩
    -- The Tate condition for type I star distinguishes index zero from positive indices.
    · cases n with
      | zero => exact ⟨W, importedTypeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, importedTypeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, importedTypeIVStar, h1, h2, h3⟩
    · exact ⟨W, importedTypeIIIStar, h1, h2, h3⟩
    · exact ⟨W, importedTypeIIStar, h1, h2, h3⟩
  -- Translate the imported witnesses back to public Kodaira symbols to establish the
  -- reverse inclusion.
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SzpiroRationalProof.conductorExponent_eq_imported : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @importedConductorExponent := by
  funext p _ E
  -- Equality of the Ogg value sets identifies their infima and hence the local conductor
  -- exponents.
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent importedConductorExponent
  rw [SzpiroRationalProof.oggValues_eq_imported]

theorem SzpiroRationalProof.conductor_eq_imported : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @importedConductor := by
  funext E
  -- Rewriting the local exponents identifies the products defining the global conductors.
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor importedConductor
  first
    | (rw [SzpiroRationalProof.conductorExponent_eq_imported]; done)
    | (rw [SzpiroRationalProof.conductorExponent_eq_imported]; rfl)

theorem SzpiroRationalProof.overRationals_eq_importedBound : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@importedRationalSzpiroBounds n W hΔ hW B hB).1) := by
  -- Unfold the rational statement to expose the four definitions that must agree with the
  -- imported bound.
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [SzpiroRationalProof.conductor_eq_imported, SzpiroRationalProof.integerConstant_eq_imported, SzpiroRationalProof.sizeRoot_eq_imported, SzpiroRationalProof.globalMinimality_eq_imported]; done)
    | (rw [SzpiroRationalProof.conductor_eq_imported, SzpiroRationalProof.integerConstant_eq_imported, SzpiroRationalProof.sizeRoot_eq_imported, SzpiroRationalProof.globalMinimality_eq_imported]; rfl)

-- The first conjunct of the imported result supplies the required bound on the
-- Weierstrass invariants.
theorem SzpiroRationalProof.szpiroInequalityOverRationals : SzpiroConjecture.OverRationals :=
  SzpiroRationalProof.overRationals_eq_importedBound.mpr fun n W hΔ hW B hB => (@importedRationalSzpiroBounds n W hΔ hW B hB).1

end ReadingEdition.SzpiroConjectureBAdapter
