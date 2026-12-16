/- Reading edition
Defines a family of explicit bounds governed by Ackermann function values ack 16 and ack
19 at s + 5, and proves them all from line, point, and pair inputs.
-/

import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.A.AckermannBoundsAssembly
import P.GeometricBounds.S.SmoothHypersurfaceIngredientBundle
import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.C.CurveHeightAckermannProof
import P.GeometricBounds.A.AckermannReductionBoundsProof
import P.GeometricBounds.D.DifferentialHeightEstimatesAssembly
import P.Curves.A.ArithmeticHeightBoundTranslations
import P.Curves.S.SplittingAndGenusHeightReductions

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

def HeightAckermannBounds2 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith2 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt2 g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith2 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt2 g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt2 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def CanonicalAckermannBounds2 : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  CanonicalHeightWith2 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def DivisorAckermannBounds2 : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt2 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt2 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem explicit_bounds_of_inputs (line : AckermannUniformBounds) (point : Genus2.AckermannPointHeightBound) (pair : AckermannReductionBounds) :
    HeightAckermannBounds2 := fun s =>
  ⟨fun n le => lineHeightWith_of_polynomial_bound effective_height_results pair_dictionary ArithmeticModel.finite_place_facts (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨discHeightAt_of_pointHeightAt effective_height_results pair_dictionary pos (point s g pos le),
        heightWith_of_expansion_height effective_height_results pair_dictionary pos ((Algebra3.uniform_iff_weighted_height_bound _ _ _ _).1
          (Approximation3.point_height_transfer_steps.top Genus2.LaurentFiltrations.gradedFamily g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨pairHeightAt_of_divisorHeightAt effective_height_results pair_dictionary pos (pair s g n pos le).2,
        poleHeightAt_of_expansion_bound effective_height_results pair_dictionary pos (StepBounds.LocalGermData.grid_extension_and_elimination.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem importedHeightAckermannBounds : HeightAckermannBounds2 := explicit_bounds_of_inputs MilnorWood2.uniform_bound curve_height_ackermann_bound ackermann_reduction_bounds

theorem importedCanonicalAckermannBounds : CanonicalAckermannBounds2 := fun s g n pos le =>
  ((curve_height_properties.comparison6 _ _ _ 0 _).2 n).2 (((importedHeightAckermannBounds s).2 g pos).2 n le).2

theorem importedDivisorAckermannBounds : DivisorAckermannBounds2 := fun s n =>
  ⟨fun two le => (genus_zero_line_reductions n two).1 s _ _ ((importedHeightAckermannBounds s).1 n le),
    fun g pos le => positive_genus_divisor_reduction g n s _ _ pos (((importedHeightAckermannBounds s).2 g pos).2 n le).1⟩

end ArithmeticCore.SmoothCurveData
