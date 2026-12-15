/- Reading edition
Extracts weighted homogeneous components to express a homogeneous ideal member using
homogeneous coefficients that vanish for generators of higher weighted degree.
-/

import Mathlib

noncomputable section
namespace ArithBounds
open MvPolynomial

private theorem weightedHomogeneousComponent_mul_homogeneous {K σ : Type} [Field K]
    {w : σ → ℕ} {g : MvPolynomial σ K} {m : ℕ} (hg : g.IsWeightedHomogeneous w m) (e : ℕ)
    (d : MvPolynomial σ K) :
    weightedHomogeneousComponent w e (d * g) =
      (if m ≤ e then weightedHomogeneousComponent w (e - m) d else 0) * g := by
  induction d using MvPolynomial.induction_on' with
  | add d d' hd hd' => rw [add_mul, map_add, hd, hd']; split_ifs <;> simp [add_mul]
  | monomial a b =>
    have hMonomialHomogeneous : (monomial a b : MvPolynomial σ K).IsWeightedHomogeneous w (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial w a b rfl
    by_cases he : e = Finsupp.weight w a + m
    · rw [he, (hMonomialHomogeneous.mul hg).weightedHomogeneousComponent_same, ite_eq_left (Nat.le_add_left m _),
        Nat.add_sub_cancel, hMonomialHomogeneous.weightedHomogeneousComponent_same]
    · rw [(hMonomialHomogeneous.mul hg).weightedHomogeneousComponent_ne e he]
      split_ifs with hm
      · rw [hMonomialHomogeneous.weightedHomogeneousComponent_ne (e - m) (by omega), zero_mul]
      · rw [zero_mul]

theorem exists_weighted_homogeneous_coeffs {K σ ι : Type} [Field K] [Fintype ι] (w : σ → ℕ)
    (g : ι → MvPolynomial σ K) (eg : ι → ℕ) {P : MvPolynomial σ K} {e : ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (eg i)) (hP : P.IsWeightedHomogeneous w e)
    (hmem : P ∈ Ideal.span (Set.range g)) :
    ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧
      ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0) := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun i => if eg i ≤ e then weightedHomogeneousComponent w (e - eg i) (d i) else 0, ?_,
    fun i => ⟨?_, fun h => ite_eq_right (by omega)⟩⟩
  · rw [← hP.weightedHomogeneousComponent_same, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      weightedHomogeneousComponent_mul_homogeneous (hg i) e (d i)
  · dsimp only
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _

end ArithBounds
