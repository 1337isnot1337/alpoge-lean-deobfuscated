/- Reading edition
Uses formal étaleness of the algebraic closure in characteristic zero to extend a rational
derivation compatibly with the canonical field embedding.
-/

module
public import P.Vojta.V.ValuationExtensionAndJacobianBounds
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.TensorValuationExtension
open KaehlerDifferential

theorem derivation_lift_to_algebraic_closure : DerivationStatement := by
  intro K _ _ D
  have : Algebra.FormallyEtale K (AlgebraicClosure K) :=
    Algebra.FormallyEtale.of_isSeparable K (AlgebraicClosure K)
  let f : Ω[K⁄ℚ] →ₗ[K] AlgebraicClosure K :=
    (Algebra.linearMap K (AlgebraicClosure K)).comp D.liftKaehlerDifferential
  let g : Ω[AlgebraicClosure K⁄ℚ] →ₗ[AlgebraicClosure K] AlgebraicClosure K :=
    (f.liftBaseChange (AlgebraicClosure K)).comp
      (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D ℚ (AlgebraicClosure K)), fun x => ?_⟩
  change g (KaehlerDifferential.D ℚ (AlgebraicClosure K) (algebraMap K _ x)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]

end ArithmeticCore.V.TensorValuationExtension
