/- Reading edition
Defines the statement that the Lie algebra attached to a number field point has size
bounded polynomially in field degree and height, with tower exponent depending on the
level.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.S.SpecialLocusAndLocalCaseData
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.L
open Siegel2 MixedShimura2
open GrowthBounds (E)
open MixedShimura2.Special2 (ComplexSubfield ht specializationData4 beta2)
def lieSizeHeightBound2 : Prop := ∀ g M, logT 7 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end ZilberPink3.L
