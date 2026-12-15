/- Reading edition
The proof identifies the public and imported conductors by matching Kodaira symbols and
showing that they yield the same sets of Ogg values. It then identifies the explicit
constants and extracts the rational Szpiro inequality from the first conjunct of the
imported result.
-/

import Statements.SzpiroConjecture
import P.Arithmetic.E.ExplicitWeierstrassConductorBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroRationalProof.tower_eq : @SzpiroConjecture.AbcStatement.tower = @_root_.StatementData.expTower := rfl

theorem SzpiroRationalProof.definitions_eq :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.ArithmeticResults.ConductorCount2.HasCoefficientOrders2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.ArithmeticResults.ConductorCount2.HasCuspAtOrigin2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.ArithmeticResults.ConductorCount2.cubicDisc2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.ArithmeticResults.ConductorCount2.HasStarOrders2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.ArithmeticResults.ConductorCount2.SatisfiesStarCondition2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.ArithmeticResults.ConductorCount2.IsModelOf2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroRationalProof.is_globally_minimal_eq : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.ArithmeticResults.ImportedIsGloballyMinimal := rfl

theorem SzpiroRationalProof.size_root_eq : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.ArithmeticResults.importedSizeRoot := rfl

theorem SzpiroRationalProof.integerConstant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant
  rw [SzpiroRationalProof.tower_eq]

theorem SzpiroRationalProof.oggValues_eq : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.ArithmeticResults.ConductorCount2.importedOggValues := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeI n, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeII, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIII, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIVStar, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIIIStar, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIIStar, h1, h2, h3⟩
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

theorem SzpiroRationalProof.conductorExponent_eq : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.ArithmeticResults.ConductorCount2.importedConductorExponent := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.ArithmeticResults.ConductorCount2.importedConductorExponent
  rw [SzpiroRationalProof.oggValues_eq]

theorem SzpiroRationalProof.conductor_eq : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.ArithmeticResults.ConductorCount2.importedConductor := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.ArithmeticResults.ConductorCount2.importedConductor
  first
    | (rw [SzpiroRationalProof.conductorExponent_eq]; done)
    | (rw [SzpiroRationalProof.conductorExponent_eq]; rfl)

theorem SzpiroRationalProof.target_matches : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@ArithmeticCore.EllipticCurves.ConductorBounds.importedRationalSzpiroBounds n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [SzpiroRationalProof.conductor_eq, SzpiroRationalProof.integerConstant_eq, SzpiroRationalProof.size_root_eq, SzpiroRationalProof.is_globally_minimal_eq]; done)
    | (rw [SzpiroRationalProof.conductor_eq, SzpiroRationalProof.integerConstant_eq, SzpiroRationalProof.size_root_eq, SzpiroRationalProof.is_globally_minimal_eq]; rfl)

theorem SzpiroRationalProof.published_result : SzpiroConjecture.OverRationals :=
  SzpiroRationalProof.target_matches.mpr fun n W hΔ hW B hB => (@ArithmeticCore.EllipticCurves.ConductorBounds.importedRationalSzpiroBounds n W hΔ hW B hB).1
