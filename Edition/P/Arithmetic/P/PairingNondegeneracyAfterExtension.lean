/- Reading edition
Shows derivations killing a characteristic zero subfield kill its algebraic elements, and
uses this to prove frame pairings stay nondegenerate after a scalar extension to an
algebraically closed field.
-/

import P.Arithmetic.C.CurveFieldReductionStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField curve2
open scoped Classical

private theorem derivation_vanishes_on_algebraic {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem pairing_nondegenerate_after_extension : NondegenerateExtensionStep := by
  intro hBound g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.saturated_of_lift_base
  have := hG.alg
  obtain ⟨hExtension10, hExt, -⟩ := hBound.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : IsCurveFunctionField Ω' F' := hExtension10
  have hgg : genus2 Ω' F' = g := by rw [hExt, hG.genus_eq]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d hdNonneg hdy using fun l : ι =>
    ((hBound.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' hDerivExtends hDerivExtensionAux using fun l : ι =>
    ((hBound.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have hDerivMap3 : ∀ l c, d' l (i c) = i (d l c) := fun l c => hDerivExtends l c
  have hDerivProp : ∀ l, VanishesOnComplex (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, hDerivMap3 l, hdNonneg l w]
    simp
  have hLinIndep : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have hBasisAux := hBound.labelSymmetry Ω' F' (by omega) _ (by
      intro w
      simp [fun l => hDerivProp l w]) hc
    letI : Algebra (fieldOfModuli Ω F) Ω' := (i.toRingHom.comp (algebraMap (fieldOfModuli Ω F) Ω)).toAlgebra
    have : CharZero (fieldOfModuli Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[fieldOfModuli Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have hSumVanish : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact derivation_vanishes_on_algebraic (K := fieldOfModuli Ω F) _
        (fun μ => hBasisAux _ (hBound.bounds11 Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := hSumVanish (y m)
    simp [hDerivMap3, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((hBound.pairing Ω' F' X').1 (d' l) 0).exists
  exact (hBound.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 hLinIndep q hq (fun l => h _ _ (ha l).1)

end ArithmeticCore.ValuedFunctionFields.Slope3
