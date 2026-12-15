/- Reading edition
States an effective Chebotarev bound giving a prime of polynomially bounded size, avoiding
a given integer, whose Frobenius in a Galois extension of number fields equals a given
element.
-/

import P.PureShimura.E.EffectiveArithmeticInputStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.E
open Matrix Complex NumberField Filter Topology
def EffectiveChebotarevFrobenius : Prop := PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.KernelTestBounds.top) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c
end PureShimura2.E
