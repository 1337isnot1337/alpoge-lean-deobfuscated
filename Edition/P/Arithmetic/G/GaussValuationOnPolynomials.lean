/- Reading edition
Promotes the Gauss norm to a genuine valuation on polynomials, shows nonzero divisors
avoid its support, and extends it to the rational function field of a transcendental
element.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

noncomputable def gaussValuationOf (hk : GaussNormAxioms L b) : Valuation (Polynomial Ω) ℝ≥0 where
  toFun := gaussNorm2 b
  map_zero' := (hk.zero 0).2 rfl
  map_one' := by rw [← C_1, hk.const, map_one]
  map_mul' := hk.mul
  map_add_le_max' := hk.add

theorem gaussValuationOf_apply (hk : GaussNormAxioms L b) (p : Polynomial Ω) : gaussValuationOf hk p = gaussNorm2 b p := rfl

theorem nonZeroDivisors_le_primeCompl (hk : GaussNormAxioms L b) :
    nonZeroDivisors (Polynomial Ω) ≤ (gaussValuationOf hk).supp.primeCompl := by
  intro p hp h
  exact nonZeroDivisors.ne_zero hp ((hk.zero p).1 h)

theorem rational_function_extension_holds : GaussValuationExistsStep := by
  intro hP L Ω F _ _ _ _ _ b hb z hz
  have hk := hP L Ω b hb
  let e := RatFunc.algEquivOfTranscendental (K := Ω) z hz
  let v := (gaussValuationOf hk).extendToLocalization (nonZeroDivisors_le_primeCompl hk) (RatFunc Ω)
  have key : ∀ p : Polynomial Ω, v (e.symm (aeval (AdjoinSimple.gen Ω z) p)) = gaussNorm2 b p := fun p => by
    have : e.symm (aeval (AdjoinSimple.gen Ω z) p) = algebraMap (Polynomial Ω) (RatFunc Ω) p := by
      rw [AlgEquiv.symm_apply_eq, RatFunc.algEquivOfTranscendental_algebraMap]
    rw [this, Valuation.extendToLocalization_apply_map_apply, gaussValuationOf_apply]
  refine ⟨v.comap (e.symm : Ω⟮z⟯ →+* RatFunc Ω), fun c => ⟨?_, ?_⟩⟩
  · have h1 : algebraMap Ω Ω⟮z⟯ c = aeval (AdjoinSimple.gen Ω z) (C c) := (aeval_C _ _).symm
    rw [Valuation.comap_apply, RingHom.coe_coe, h1, key, hk.const]
  · have h1 : AdjoinSimple.gen Ω z - algebraMap Ω Ω⟮z⟯ c =
        aeval (AdjoinSimple.gen Ω z) (X - C c) := by simp
    rw [Valuation.comap_apply, RingHom.coe_coe, h1, key, hk.lin]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
