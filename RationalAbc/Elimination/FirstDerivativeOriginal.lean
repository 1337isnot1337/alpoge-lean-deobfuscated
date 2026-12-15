import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Certificates.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Original first Witt derivative identities

Project 11, P.M44118:294–356. Original mathematics:
Alpöge–Anonymous–Claude. Reuse the accepted carry declarations from
P.M59446; preserve the original three-part triangular theorem,
product rule, partial-sum formula and descending induction.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section FirstDerivatives

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M44118 · lines 294–309 · w794605
theorem first_derivative_variable [DecidableEq ι] (v u : WittCoordIdx dep) :
    (u = v → wittDerivative p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 →
      wittDerivative p K (Finsupp.single v 1) (X u) = 0) ∧
    wittDerivative p K (Finsupp.single v 1) (X u) ∈
      MvPolynomial.supported K {t : WittCoordIdx dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [wittDerivative_eq_coeff, expand_linear_coeff]
  refine ⟨?_, fun h => ?_, add_mem ?_ (carry_coeff_supported u _)⟩
  · rintro rfl
    rw [carry_linear_coeff_zero (fun h => lt_irrefl _ h.2)]
    simp
  · have hne : u ≠ v := by
      rintro rfl
      simp at h
    rw [carry_linear_coeff_zero (fun hv => h.elim (fun h => h hv.1.symm) fun h => lt_asymm h hv.2)]
    simp [hne]
  · split_ifs
    exacts [one_mem _, zero_mem _]

-- Project 11 · P.M44118 · lines 311–315 · w240751
private theorem first_derivative_mul [DecidableEq ι] (v : WittCoordIdx dep)
    (Q R : WittCoordinatePolynomial K dep) :
    wittDerivative p K (Finsupp.single v 1) (Q * R) =
      wittDerivative p K (Finsupp.single v 1) Q * R +
        Q * wittDerivative p K (Finsupp.single v 1) R := by
  rw [derivative_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [derivative_zero, add_comm]

-- Project 11 · P.M44118 · lines 317–338 · w755816
theorem first_derivative_partial_sum [Finite ι] [DecidableEq ι] (v : WittCoordIdx dep)
    (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K (Finsupp.single v 1) Q =
      ∑ u : WittCoordIdx dep, wittDerivative p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : WittMultiIndex dep) ≠ Finsupp.single v 1 :=
      (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [wittDerivative_eq_coeff]
    have hc : expandAtSum p dep K (C c) =
        (C (C c) : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) :=
      (expandAtSum p dep K).commutes c
    rw [hc]
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [first_derivative_mul, hQ, Finset.sum_mul]
    have h : Q * wittDerivative p K (Finsupp.single v 1) (X u) =
        ∑ t : WittCoordIdx dep, wittDerivative p K (Finsupp.single v 1) (X t) *
          (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

-- Project 11 · P.M44118 · lines 340–356 · w279293
theorem partial_zero_of_first_derivatives_zero [Finite ι] [DecidableEq ι]
    {l : ι} {Q : WittCoordinatePolynomial K dep}
    (h : ∀ v : WittCoordIdx dep, v.1.1 = l →
      wittDerivative p K (Finsupp.single v 1) Q = 0)
    (v : WittCoordIdx dep) (hv : v.1.1 = l) : pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := first_derivative_partial_sum (p := p) v Q
    rw [h v hv, Finset.sum_eq_single v, (first_derivative_variable v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(first_derivative_variable v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hv
        have hlevel : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun he =>
          hu (Subtype.ext (Prod.ext hlt.1 he.symm))
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end FirstDerivatives
end RationalAbcReading.Elimination
