/- Reading edition
Shows that every constraint splits into a strict constraint or two CM coordinates, and
uses finiteness of strictly constrained points on curves to derive the Zilber–Pink
statement.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

namespace Isogeny

theorem strict_or_both_cm_of_constraint (hIndexJ : ModularUnlikelyIntersections.J.IsogenyPreservesCM) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsSpecialCoordinatePair x i k) :
    strictConstraint x i k ∨ (i ≠ k ∧ strictConstraint x i i ∧ strictConstraint x k k) := by
  unfold IsSpecialCoordinatePair at h
  by_cases hik : i = k
  · left
    unfold strictConstraint
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : IsCM2 (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold strictConstraint
        rw [if_pos rfl]
        exact hc
      · unfold strictConstraint
        rw [if_pos rfl]
        exact (hIndexJ N _ _ hN).1 hc
    · left
      unfold strictConstraint
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def seq2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ complexZeroLocus p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ strictConstraint x t.1 t.2.1 ∧
    strictConstraint x t.2.2.1 t.2.2.2}

theorem nondegenerate_of_non_special {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : IsNonSpecialIdeal p) (T : Finset (Fin n)) :
    IsModularlyGeneric T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem diag_sym2_ne_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end Isogeny

open Isogeny in
theorem zilber_pink_of_curve_finiteness (hC : uniformLevelBound) (hIndexJ : ModularUnlikelyIntersections.J.IsogenyPreservesCM) : ZilberPinkStatement := by
  intro A B hA hU K _ _ _ n p hp hdim hGen
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (seq2 p t).Finite := by
    intro t
    by_cases hNonzero : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 hNonzero
        (nondegenerate_of_non_special hGen _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (hNonzero hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', hNonzero, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases strict_or_both_cm_of_constraint hIndexJ h1 with g1 | ⟨hik, ga, gb⟩
  · rcases strict_or_both_cm_of_constraint hIndexJ h2 with g2 | ⟨hik', hSecondCase, gb'⟩
    · exact ⟨(i, k, i', k'), hx, hNonzero, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, diag_sym2_ne_of_ne hik', hSecondCase, gb'⟩
  · exact ⟨(i, i, k, k), hx, diag_sym2_ne_of_ne hik, ga, gb⟩

theorem zilber_pink_step_holds : ZilberPinkStep := fun hC hIndexJ => zilber_pink_of_curve_finiteness hC hIndexJ

theorem zilber_pink_of_curve_finiteness_uncond (hC : uniformLevelBound) : ZilberPinkStatement := zilber_pink_of_curve_finiteness hC ModularUnlikelyIntersections.J.isogeny_preserves_cm_spec

end ModularUnlikelyIntersections.C
