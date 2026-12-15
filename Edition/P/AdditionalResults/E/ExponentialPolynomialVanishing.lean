/- Reading edition
Proves algebraic properties of e^{2πiu} and uses infinitely many periodic translates to
show that a polynomial in u with periodic coefficients vanishing on the upper half-plane
has all coefficients vanishing.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripDominance

open Complex Metric Polynomial

theorem exp_two_pi_i_add (u v : ℂ) : ModularUnlikelyIntersections.expTwoPiI (u + v) = ModularUnlikelyIntersections.expTwoPiI u * ModularUnlikelyIntersections.expTwoPiI v := by
  unfold ModularUnlikelyIntersections.expTwoPiI
  rw [mul_add, Complex.exp_add]

theorem expTwoPiI_nat_mul2 (k : ℕ) (v : ℂ) : ModularUnlikelyIntersections.expTwoPiI ((k : ℂ) * v) = ModularUnlikelyIntersections.expTwoPiI v ^ k := by
  unfold ModularUnlikelyIntersections.expTwoPiI
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem expTwoPiI_add_nat (u : ℂ) (m : ℕ) : ModularUnlikelyIntersections.expTwoPiI (u + m) = ModularUnlikelyIntersections.expTwoPiI u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, ModularUnlikelyIntersections.expTwoPiI_add_one, ih]

theorem expTwoPiI_mem_ball {u : ℂ} (hu : u ∈ ModularUnlikelyIntersections.upperHalf) : ModularUnlikelyIntersections.expTwoPiI u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, ModularUnlikelyIntersections.norm_expTwoPiI2]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem differentiable_expTwoPiI2 : Differentiable ℂ ModularUnlikelyIntersections.expTwoPiI := by
  unfold ModularUnlikelyIntersections.expTwoPiI
  fun_prop

theorem range_expTwoPiI_infinite : (Set.range (fun m : ℕ => ModularUnlikelyIntersections.expTwoPiI (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [ModularUnlikelyIntersections.norm_expTwoPiI2] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem poly_coeffs_zero_of_infinite {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have hEvalEqSum : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, hEvalEqSum]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end ModularUnlikelyIntersections.A.StripDominance

namespace ModularUnlikelyIntersections.A

open ModularUnlikelyIntersections.A.StripDominance

theorem poly_q_coeffs_vanish : ModularUnlikelyIntersections.A.PolyQCoeffVanish := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine poly_coeffs_zero_of_infinite (fun i => φ i (ModularUnlikelyIntersections.expTwoPiI u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ ModularUnlikelyIntersections.upperHalf := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [expTwoPiI_add_nat] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end ModularUnlikelyIntersections.A
