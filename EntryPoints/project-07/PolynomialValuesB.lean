import Statements.PolynomialValues
import P.M06320

/-!
Combine the degree-two result with the packing result for sectors.

Source · project-07 · Statements.PolynomialValuesProvedB · lines 1–18
-/

namespace ReadingEdition.PolynomialValuesBAdapter

open w439130.v648205.w540248 renaming
  w303375 → degreeTwoProof,
  w337433 → sourceSector,
  w857601 → sourceDegreeTwo
open w439130.v648205.w519749 renaming
  w849908 → packingProof,
  w519749 → sourceSectorPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceSectorPacking_eq : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @sourceSectorPacking := rfl
theorem sourceSector_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @sourceSector := rfl
theorem sourceDegreeTwo_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @sourceDegreeTwo := rfl

theorem target_eq : PolynomialValues.Sectors = (sourceDegreeTwo ∧ sourceSectorPacking) := rfl

theorem polynomialSectors : PolynomialValues.Sectors := Eq.mpr target_eq (⟨degreeTwoProof, packingProof⟩ : sourceDegreeTwo ∧ sourceSectorPacking)

end ReadingEdition.PolynomialValuesBAdapter
