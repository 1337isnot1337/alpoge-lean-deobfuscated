/- Reading edition
Shows two monic polynomials agreeing up to nonzero scalars are equal, and builds uniform
plane presentations over a ring whose discriminant specializes correctly under every
complex embedding.
-/

import P.GeometricBounds.U.UniversalPlaneRelationCoefficients
import P.GeometricBounds.S.ScaledGramPolynomialSpecialization
import P.GeometricBounds.S.StandardFiltrationPolynomialDecomposition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private theorem monic_eq_of_const_mul_eq {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem uniform_presentation_holds : UniformPresentationStep := by
  intro cl hAux fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf hfDeg hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ hfDeg
  obtain ⟨e, he⟩ := exists_universal_relation_coeffs hfDeg hfm
  obtain ⟨G, hG⟩ := exists_scaled_gram_polynomial hk (fun a : Fin k => f_mem_ring5 C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := hAux.1 g _ hV
  have hφ' : IsMonicPole k φ'.1 := h₁ ▸ hfDeg.map ρ
  have hf' : IsMonicPole (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), f_mem_ring5 _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨hUpperBound, hD⟩, -⟩, hRefl, hEstimate, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.exists_matrix_expansion h
  obtain ⟨hMonicRelation, c₁, -, hCoeffProp⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_aeval2] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := hEstimate D b hD hb
  obtain ⟨E, hEStep, hE, hEDeg⟩ := hL _ g φ' f' h hA hφ' hf' fun a => isMonicPole_f cl hV (Nat.le_add_right _ _)
  have hFlBound := eventually_fiber_ncard_eq fl hA hk hφ' hf'
  have hChiMonic := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have hEEq : E = χ.map ρ ^ 2 * D := monic_eq_of_const_mul_eq (c' := c₁ ^ 2 * c₂) hc' hEStep (hChiMonic.mul hUpperBound) <|
    eq_of_cofinite_eval_eq <| hFlBound.mono fun T hT => by
      rw [eval_mul, eval_C, ← hEDeg T hT, hRefl b h M T hM, hCoeffProp, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have hDNatDeg : D.natDegree = d := by
    rw [hEEq, hChiMonic.natDegree_mul hUpperBound, (hχ.map ρ).natDegree_pow, hMonicRelation] at hE
    omega
  have hGMap : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := eq_of_cofinite_eval_eq <| by
    filter_upwards [hFlBound, (E.finite_setOfPred_isRoot hEStep.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [hEDeg T hT]; exact mul_ne_zero hc' hT'), hEDeg T hT, hEEq]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [monicPolynomial_of_coeffs hUpperBound hDNatDeg]
  · rw [monicPolynomial_of_coeffs hUpperBound hDNatDeg, map_divByMonic _ (hχ.pow _), hGMap, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end ArithmeticCore.MilnorWood2.LaurentBasics
