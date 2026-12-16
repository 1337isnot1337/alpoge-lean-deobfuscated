/- Reading edition
Shows how evaluating generic Witt variables into the fraction field behaves, including
injectivity, a nonzero denominator coefficient and the inverse identity, then derives a
filtration chain from a forward chain hypothesis.
-/

import P.Arithmetic.F.ForwardChainParameterBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem graph_family_inl_eq_localized : D.trivialAbelianVariety ∘ Sum.inl = D.localizedUniversal := rfl

private theorem localized_eval_eq_algebra_map (F : UniformCoordPolynomial (PrimeFieldClosure p) D.n α) :
    ev (PrimeFieldClosure p) (fun _ : α => D.n) D.localizedUniversal F = algebraMap _ D.Field F := by
  have h : ev (PrimeFieldClosure p) (fun _ : α => D.n) D.localizedUniversal = IsScalarTower.toAlgHom (PrimeFieldClosure p) (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X, IsScalarTower.coe_toAlgHom', localizedUniversal, WittVector.map_coeff]
    simp [wittVariables, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem localized_witt_eval_eq_map (P : MvPolynomial α (ResidueClosureWittVectors p)) :
    evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal P =
      WittVector.map (algebraMap (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field) (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) P) := by
  rw [evalWittPolynomial, evalWittPolynomial, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_denominator_frobenius_power : pull p (PrimeFieldClosure p) D.n .inl D.denominatorFrobeniusPower2 = denominatorFrobeniusPower p (PrimeFieldClosure p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (ArithmeticCore.V.QuotientClosure.Construction14.map_pull_eval_wittVariables (p := p) (K := PrimeFieldClosure p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [denominatorFrobeniusPower2, map_pow, denominatorFrobeniusPower, evalWittPolynomial, evalWittPolynomial, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem graph_den_coeff_zero_ne_zero : (evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [graph_family_inl_eq_localized, localized_witt_eval_eq_map, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.denNeZero ?_
  rw [← pull_denominator_frobenius_power, denominatorFrobeniusPower2, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem den_mul_inverse_den_eq_one : evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den * D.inverseDenominator = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.graph_den_coeff_zero_ne_zero)

theorem den_mul_graph_coord_eq_num (l : β) :
    evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) D.den * D.trivialAbelianVariety (.inr l) = evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) (D.num l) := by
  rw [graph_family_inl_eq_localized, show D.trivialAbelianVariety (.inr l) = D.inverseDenominator * evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.num l) from rfl,
    ← mul_assoc, den_mul_inverse_den_eq_one, one_mul]

theorem gen_succ_pull (F : UniformCoordPolynomial (PrimeFieldClosure p) D.n α) : D.graphEval2 (pull p (PrimeFieldClosure p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [graphEval2, (D.split_gadget_property_all_levels Sum.inl Sum.inl_injective).2.2.1, graph_family_inl_eq_localized, localized_eval_eq_algebra_map]

theorem graph_base_eval_injective : Function.Injective (ev (PrimeFieldClosure p) (fun _ : α => D.n) (D.trivialAbelianVariety ∘ .inl)) := by
  intro F G h
  rw [graph_family_inl_eq_localized, localized_eval_eq_algebra_map, localized_eval_eq_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem exists_forward_chain (h : ForwardChain p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field, D.IsForwardChain 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.trivialAbelianVariety D.inverseDenominator D.den_mul_inverse_den_eq_one fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
