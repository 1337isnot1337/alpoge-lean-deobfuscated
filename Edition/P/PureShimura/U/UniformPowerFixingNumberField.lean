/- Reading edition
Proves that for a finite-dimensional subfield E of ℂ there is a uniformly bounded positive
exponent N such that every N-th power of a field automorphism of ℂ fixes E pointwise.
-/

import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.F.FactorialGaloisPowersFixAlgebraics
import P.SpecialPoints.A.AckermannIterationArithmetic
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Polynomial IntermediateField NumberField
open Transfer4 (RulePiece coordWeight)
open PadicFrobeniusLift (tailComplementSum)
open Top (TriBits)
open Top.RealRootApproximation
variable {k E : TriBits} {σ τ : IsIntegralAutomorph} {p : ℕ} {v : RulePiece p}
theorem exists_uniform_power_fixing_field (E : TriBits) [FiniteDimensional ℚ E] : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition E) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun N => 0 < N ∧ ∀ σ : IsIntegralAutomorph, Invariant2 E (σ ^ N) :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 1 (exists_pow_fixedByStabilizer E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, PureShimuraBounds2.Setup6.toPoint2 (j := 0) b l, r.factorial_pos, e ▸ PureShimuraBounds2.QuantitativeReduction.CoordPolynomial.factorial_power_fixes_adjoin r z a⟩
end PureShimura2.hasTranslationInvariantSize
