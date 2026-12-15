import Statements.PolynomialValues
import P.Arithmetic.S.SectorDegreeTwoAssembly

/-!
Combine the degree-two result with the packing result for sectors.

Source · project-07 · Statements.PolynomialValuesProvedB · lines 1–18
-/

namespace ReadingEdition.PolynomialValuesBAdapter

open ArithmeticCore.Deduction2.SectorPacking2 (degreeTwoProof sourceSector sourceDegreeTwo)
open ArithmeticCore.Deduction2.sourceSectorPacking (packingProof sourceSectorPacking)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceSectorPacking_eq : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @sourceSectorPacking := rfl
theorem sourceSector_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @sourceSector := rfl
theorem sourceDegreeTwo_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @sourceDegreeTwo := rfl

theorem target_eq : PolynomialValues.Sectors = (sourceDegreeTwo ∧ sourceSectorPacking) := rfl

theorem polynomialSectors : PolynomialValues.Sectors := Eq.mpr target_eq (⟨degreeTwoProof, packingProof⟩ : sourceDegreeTwo ∧ sourceSectorPacking)

end ReadingEdition.PolynomialValuesBAdapter
