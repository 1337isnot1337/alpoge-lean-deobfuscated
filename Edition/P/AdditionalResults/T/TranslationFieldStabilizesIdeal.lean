/- Reading edition
Relates vanishing along same-class branches to ideal membership, clears denominators of
rational evaluations, differentiates polynomials along flows, and proves translation
fields preserve the vanishing ideal.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.S.StabilizerLieSubalgebra
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.StabilizerAlgebra

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem complex_det_eq_one (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem denominator_ne_zero_of_im_pos (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hLowerLeftMulImZero : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 hLowerLeftMulImZero with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := complex_det_eq_one g
  rw [hc, hd] at h3
  simp at h3

theorem differentiable_eval_restrict {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hEvalHom3 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [hEvalHom3]
    exact hp.add hq
  | mul_X p k hp =>
    have hEvalHom3 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [hEvalHom3]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem vanishes_iff_mem {n : ℕ} {α0 : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n} {α : ℂ → Fin n → ℂ} (hg : ModularUnlikelyIntersections.I.Good α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ ModularUnlikelyIntersections.upperHalf, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ ModularUnlikelyIntersections.I.vanishingSet2 α0 S0 :=
  hg _ (differentiable_eval_restrict Q).differentiableOn

theorem rational_eval_clear_denominators {σ : Type} (Nf denomPoly2 : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (denomPoly2 k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (denomPoly2 k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨numeratorP, denominatorP, h1⟩ := hp
    obtain ⟨numeratorQ, E2, h2⟩ := hq
    refine ⟨numeratorP * E2 + numeratorQ * denominatorP, denominatorP * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * denomPoly2 k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem hasDerivAt_eval_along_flow {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have hEvalHom3 : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [hEvalHom3]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have hEvalHom3 : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [hEvalHom3]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem branch_add_nat {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ModularUnlikelyIntersections.UpperHalfPlaneParametrization.beta_add_one P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end ModularUnlikelyIntersections.I.StabilizerAlgebra

namespace ModularUnlikelyIntersections.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem translation_field_stabilizes : ModularUnlikelyIntersections.I.TranslationFieldStabilizes := by
  intro n X γ P hPSpec13 hQCriterion Q hQ
  have hQa := (StabilizerAlgebra.vanishes_iff_mem hQCriterion Q).2 hQ
  apply (StabilizerAlgebra.vanishes_iff_mem hQCriterion _).1
  intro u hu
  have hBetaImPos : ∀ k : Fin n, 0 < (P.β u k).im := fun k => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let denomPoly2 : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (denomPoly2 k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [denomPoly2]
  have hEvalNatNeZero : ∀ (m : ℕ) k, (denomPoly2 k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply StabilizerAlgebra.denominator_ne_zero_of_im_pos
    simpa using hBetaImPos k
  obtain ⟨numerator, E, hEvalRatio⟩ := StabilizerAlgebra.rational_eval_clear_denominators Nf denomPoly2 Q
  have hNumeratorEvalNatZero : ∀ m : ℕ, numerator.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ ModularUnlikelyIntersections.upperHalf := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := hEvalRatio m (hEvalNatNeZero m)
    rw [← h1]
    have hEvalHom3 : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (denomPoly2 k).eval (m : ℂ)) =
        fun k : X.S0 => ModularUnlikelyIntersections.I.actedBranch γ P (u + m) k := by
      funext k
      simp only [ModularUnlikelyIntersections.I.actedBranch, ModularUnlikelyIntersections.act2, ModularUnlikelyIntersections.mobius_action, StabilizerAlgebra.branch_add_nat, hN, hD]
    rw [hEvalHom3, h0, zero_mul]
  have hP0 : numerator = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact hNumeratorEvalNatZero m
  have hEventuallyEvalNeZero : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (denomPoly2 k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (denomPoly2 k)).continuousAt.eventually_ne (by simpa using hEvalNatNeZero 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (denomPoly2 k).eval s
  have hEvalEventuallyZero : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hEventuallyEvalNeZero] with s hs
    obtain ⟨hE, h1⟩ := hEvalRatio s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := hEvalNatNeZero 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (denomPoly2 k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have hDetNe21 := StabilizerAlgebra.complex_det_eq_one (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, denomPoly2, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * hDetNe21
  have hw : ∀ k, eval (x 0) (ModularUnlikelyIntersections.I.quadraticAtVariable (ModularUnlikelyIntersections.I.translationField γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := hEvalNatNeZero 0 k
    have hDetNe21 := StabilizerAlgebra.complex_det_eq_one (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, ModularUnlikelyIntersections.I.quadraticAtVariable, ModularUnlikelyIntersections.I.translationField, ModularUnlikelyIntersections.I.exists_lattice_matrix_factorization, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * hDetNe21
  have hEvalDeriv := StabilizerAlgebra.hasDerivAt_eval_along_flow _ x v 0 hx hw Q
  have hEvalDerivZero : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hEvalEventuallyZero
  have hDerivEqZero := hEvalDeriv.unique hEvalDerivZero
  have hx0 : x 0 = fun k : X.S0 => ModularUnlikelyIntersections.I.actedBranch γ P u k := by
    funext k
    simp [x, hN, hD, ModularUnlikelyIntersections.I.actedBranch, ModularUnlikelyIntersections.act2, ModularUnlikelyIntersections.mobius_action]
  rw [hx0] at hDerivEqZero
  exact hDerivEqZero

end ModularUnlikelyIntersections.I
