/- Reading edition
Shows the SL2(ℤ) push action is linear and bracket compatible, relates Möbius composition
with branch actions, and deduces from extreme fields that bracket automorphisms intertwine
the push actions.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.T.TranslationFieldStabilizesIdeal
import P.AdditionalResults.S.SlTwoSimplicityAndFieldIndependence
import P.AdditionalResults.B.BracketAutomorphismBasisFormulas
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

theorem push_add (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem push_smul (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem bracket_push_eq_push_bracket (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : monoElt (push g p) (push g r) = push g (monoElt p r) := by
  rw [bracket_push_eq_det_smul, sl2_det_rat, one_smul]

theorem intertwines_of_basis_ends (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (hePrimeNe : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have hPushClosedAdd : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [push_add, map_add, map_add, push_add, hp, hq]
  have hPushClosedSmul : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [push_smul, map_smul, map_smul, push_smul, hp]
  have hPushCompat : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (monoElt p r)) = push h (θ (monoElt p r)) := by
    intro p r hp hr
    rw [← bracket_push_eq_push_bracket, hMul15, hp, hr, hMul15, bracket_push_eq_push_bracket]
  have hPushFirstBasis : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := hPushClosedSmul e⁻¹ _ h0
    have hIdem4 : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [hIdem4] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := hPushClosedSmul e'⁻¹ _ h2
    have hIdem4 : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [hePrimeNe]
    rwa [hIdem4] at this
  have hPushSecondBasis : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := hPushClosedSmul (1 / 2) _ (hPushCompat _ _ hPushFirstBasis E2)
    rwa [half_bracket_e0_e2] at this
  exact rat3_induction_on_basis (fun q => θ (push g q) = push h (θ q)) hPushClosedAdd hPushClosedSmul hPushFirstBasis hPushSecondBasis E2

theorem congr_on {n : ℕ} (α0 : UpperHalfPlaneParametrization n) {α α' : ℂ → Fin n → ℂ} (h : Good α0 α)
    (he : ∀ u ∈ upperHalf, α u = α' u) : Good α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem changeCoordinates_mul (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) : mobius_action (g * h) z = mobius_action g (mobius_action h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, mul_smul]

theorem arithmeticAction_actedBranch {n : ℕ} (γ gammas : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) :
    act2 γ (actedBranch gammas P u) = actedBranch (γ * gammas) P u := by
  funext k
  simp only [act2, actedBranch, Pi.mul_apply]
  rw [changeCoordinates_mul _ _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k)]

theorem automorphism_intertwines_proof (hPairs4 : ExtremeFieldsExist) : AutomorphismIntertwinesPush := by
  intro n X i hi k hk _ θ hMul15 hθ γ hγ
  have hOverTransform : ∀ (gammas : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), Over P X.C →
      Good X.α0 (actedBranch gammas P) →
      θ (push (γ i) (translationField gammas P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (translationField gammas P X.S0 ⟨i, hi⟩)) := by
    intro gammas P hP hg
    have hξ := translation_field_stabilizes n X gammas P hP hg
    have hg' : Good X.α0 (actedBranch (γ * gammas) P) :=
      congr_on _ (hγ _ hg) (fun u hu => arithmeticAction_actedBranch γ gammas P hu)
    have hTransferred := translation_field_stabilizes n X (γ * gammas) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ hTransferred
    rw [← push_translationField γ gammas P X.S0 ⟨k, hk⟩, ← push_translationField γ gammas P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨gammas, hFirstAuxBound, hP1, hg1, e, he, hx1⟩, ⟨secondGamma, hSecondAuxBound, hP2, hg2, e', hePrimeNe, hx2⟩⟩ := hPairs4 n X i hi
  have h0 := hOverTransform gammas hFirstAuxBound hP1 hg1
  have h2 := hOverTransform secondGamma hSecondAuxBound hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact intertwines_of_basis_ends θ hMul15 (γ i) (γ k) e he.ne' h0 e' hePrimeNe.ne' h2

end ModularLieProofs

theorem automorphism_intertwines_of_extremes (h : ExtremeFieldsExist) : AutomorphismIntertwinesPush := ModularLieProofs.automorphism_intertwines_proof h

end ModularUnlikelyIntersections.I
