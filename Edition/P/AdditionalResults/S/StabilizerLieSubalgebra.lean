/- Reading edition
Computes the quadratic-coefficient derivation on generators, shows it is additive and
bracket compatible, proves the vanishing ideal is a submodule, and concludes stabilizing
fields form a rational Lie subalgebra.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.StabilizerAlgebra

open MvPolynomial

noncomputable section

theorem shift_derivation_X {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    ModularUnlikelyIntersections.I.shiftDerivation ξ (X k) = ModularUnlikelyIntersections.I.quadraticAtVariable (ξ k) k := by
  simp [ModularUnlikelyIntersections.I.shiftDerivation, mkDerivation_X]

theorem shiftDerivation_vectorPoly {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    ModularUnlikelyIntersections.I.shiftDerivation ξ (ModularUnlikelyIntersections.I.quadraticAtVariable p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * ModularUnlikelyIntersections.I.quadraticAtVariable (ξ k) k := by
  simp only [ModularUnlikelyIntersections.I.quadraticAtVariable, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, shift_derivation_X, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem derivation_add {σ : Type} (ξ baseHom2 : σ → Fin 3 → ℚ) :
    ModularUnlikelyIntersections.I.shiftDerivation (ξ + baseHom2) = ModularUnlikelyIntersections.I.shiftDerivation ξ + ModularUnlikelyIntersections.I.shiftDerivation baseHom2 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, shift_derivation_X, ModularUnlikelyIntersections.I.quadraticAtVariable, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem shiftDerivation_smul2 {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    ModularUnlikelyIntersections.I.shiftDerivation (q • ξ) = (q : ℂ) • ModularUnlikelyIntersections.I.shiftDerivation ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, shift_derivation_X, ModularUnlikelyIntersections.I.quadraticAtVariable, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem shift_derivation_zero {σ : Type} : ModularUnlikelyIntersections.I.shiftDerivation (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [shift_derivation_X, ModularUnlikelyIntersections.I.quadraticAtVariable]

theorem zero_mem_vanishingIdeal {n : ℕ} (α0 : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0 :=
  fun u _ => by simp

theorem add_mem_vanishingIdeal {n : ℕ} {α0 : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0) (h' : Q' ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0) : Q + Q' ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem sub_mem_vanishingIdeal {n : ℕ} {α0 : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0) (h' : Q' ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0) : Q - Q' ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem smul_mem_vanishingIdeal {n : ℕ} {α0 : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0) : c • Q ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end ModularUnlikelyIntersections.I.StabilizerAlgebra

namespace ModularUnlikelyIntersections.I

open MvPolynomial

theorem derivation_bracket_hom : ModularUnlikelyIntersections.I.DerivationBracketHom := by
  intro σ ξ baseHom2
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [StabilizerAlgebra.shift_derivation_X]
  simp only [StabilizerAlgebra.shiftDerivation_vectorPoly]
  simp only [ModularUnlikelyIntersections.I.bracketField, ModularUnlikelyIntersections.I.monoElt, ModularUnlikelyIntersections.I.quadraticAtVariable,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem stabilizer_is_lie_subalgebra : ModularUnlikelyIntersections.I.StabilizerIsLieSubalgebra := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [StabilizerAlgebra.shift_derivation_zero]
    exact StabilizerAlgebra.zero_mem_vanishingIdeal α0 S0
  · intro ξ hξ baseHom2 hMem90 Q hQ
    rw [StabilizerAlgebra.derivation_add, Derivation.add_apply]
    exact StabilizerAlgebra.add_mem_vanishingIdeal (hξ Q hQ) (hMem90 Q hQ)
  · intro q ξ hξ Q hQ
    rw [StabilizerAlgebra.shiftDerivation_smul2, Derivation.smul_apply]
    exact StabilizerAlgebra.smul_mem_vanishingIdeal _ (hξ Q hQ)
  · intro ξ hξ baseHom2 hMem90 Q hQ
    rw [ModularUnlikelyIntersections.I.derivation_bracket_hom, Derivation.commutator_apply]
    exact StabilizerAlgebra.sub_mem_vanishingIdeal (hξ _ (hMem90 Q hQ)) (hMem90 _ (hξ Q hQ))

end ModularUnlikelyIntersections.I
