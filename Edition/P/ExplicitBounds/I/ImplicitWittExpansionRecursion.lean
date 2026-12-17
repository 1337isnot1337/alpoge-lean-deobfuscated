/- Reading edition
Defines recursion using earlier sequence entries and proves its defining equation under
prefix dependence. It bounds the total degree of a partial derivative by the total degree
of the polynomial. It gives the coefficient formula for the Witt translation that keeps
coefficients up to the chosen index and zeroes the rest.
-/

import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

noncomputable section

namespace ArithBounds.ProjectiveEstimates.WittDegree

namespace DegreeBounds2

open MvPolynomial WittAuxiliary

section SeqSection

def recursiveSeq {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursiveSeq step k else 0) j
termination_by j

theorem recursiveSeq_eq {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hStepCongr : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursiveSeq step j = step (recursiveSeq step) j := by
  rw [recursiveSeq]
  exact hStepCongr _ _ _ fun k hk => by simp [hk]

end SeqSection

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem totalDegree_pderiv_le3 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_translateWitt {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (EquivariantBasisChanges.translateWitt j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end DegreeBounds2

end ArithBounds.ProjectiveEstimates.WittDegree
