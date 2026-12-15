/- Reading edition
Rewrites x/a^(2s+2) as x/aˢ·(a⁻¹)^(s+2) and uses lifted growth bounds to derive integral
bounds from weight estimates.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace integral_bounds_from_weight_estimates

theorem alg_of_size_mono2 {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 _ Unit g g' H H).1 h hb, he⟩

theorem valuation_subring_bound_mono {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : IsBoundedDivisorial s τ O) : IsBoundedDivisorial s' τ O := by
  obtain ⟨z, hz, hAtomCount2, hp⟩ := hs
  exact ⟨z, hz, fun i => alg_of_size_mono2 h (hAtomCount2 i), hp⟩

theorem div_pow_two_mul_add_two {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem upper_bound2 {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.add_le_iterate 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.val_add_le h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.growth_le_step h3) (by norm_num)

end integral_bounds_from_weight_estimates

theorem integral_bounds_from_weight_estimates : IntegralBoundsFromWeightEstimates := by
  intro hGridEval G G' hL hU5 hPIn hPBound2 hCut s n X hs
  obtain ⟨-, hP⟩ := hGridEval n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, hFrameCond⟩ := hP s hs
  let C : CombinedExplicitBoundsForm.DifferentialFieldPresentation d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := integral_bounds_from_weight_estimates.upper_bound2 hL s
  have hAevalY : C.StructuralData (2 * s + 2) C.y := ⟨hFrameCond.1, fun i => by
    show AlgOfSize2 _ (y ∘ T) _
    rw [hyT]; exact hFrameCond.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := hU5 (2 * s + 2) d C hAevalY
    rw [hτ] at hO
    exact ⟨H, hH, (polynomial_bound_properties2 _ Unit _ _ H H).1 hG hB,
      fun O hc hWitness x hx j => (hO O hc hWitness).2 x hx j⟩
  · obtain ⟨N, e, he, homogeneous_eq_span_variable_pow⟩ := hPIn (2 * s + 2) d C hAevalY
    rw [hτ] at homogeneous_eq_span_variable_pow
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => homogeneous_eq_span_variable_pow x hx fun l O hO => ?_⟩
    · have h := integral_bounds_from_weight_estimates.alg_of_size_mono2 hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [integral_bounds_from_weight_estimates.div_pow_two_mul_add_two]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.StructuralData (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := integral_bounds_from_weight_estimates.alg_of_size_mono2 (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun hOff2 hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', hFirst, h2', hTLe⟩ := hPBound2 (2 * s + 2) d N C w φ O hAevalY hw' hgen hc hφ
      rw [hτ] at hFirst
      exact ⟨O', integral_bounds_from_weight_estimates.valuation_subring_bound_mono hG hFirst, h2', hTLe⟩
    · have hStep3 := integral_bounds_from_weight_estimates.valuation_subring_bound_mono (by omega : s ≤ 2 * s + 2) hOff2
      rw [← hτ] at hStep3
      obtain ⟨a, ha, hab, hc⟩ := hCut (2 * s + 2) d N C w O hAevalY hw' hStep3 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end ArithmeticCore.MilnorWood2.Cone
