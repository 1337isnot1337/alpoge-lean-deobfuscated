/- Reading edition
Proves the invariant set algebraicity goal by relating the action of iterated
automorphisms on places to iterates of the induced action on places.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem invariant_set_algebraicity_holds : InvariantSetAlgebraicityGoal := by
  intro hA hH L K _ _ _ _ φ hφ Q hQ
  have it : ∀ (n : ℕ) P, act2 (φ ^ n) P = (act2 φ)^[n] P := fun n P => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  have p0 : 0 < orbitLength φ Q := Function.IsPeriodicPt.minimalPeriod_pos hφ.orderOf_pos
    ((it _ Q).symm.trans (by rw [pow_orderOf_eq_one]; rfl))
  have hψ := hφ.pow (n := orbitLength φ Q)
  have m1 : orderOf (φ ^ orbitLength φ Q) ≠ 1 := fun h => pow_ne_one_of_lt_orderOf p0.ne' hQ (orderOf_eq_one_iff.1 h)
  have m0 := hψ.orderOf_pos
  have key : ∀ T : Finset (Place5 L K), (∀ P ∈ T, (act2 φ)^[orbitLength φ Q] P = P) → T.card ≤ 2 * genus2 L K + 2 := fun T hT => by
    obtain ⟨h, Z, hZProp, hZSpec⟩ := hH L K _ hψ
    have one : ∀ P ∈ T, orbitLength (φ ^ orbitLength φ Q) P = 1 := fun P hP =>
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 ((it _ P).trans (hT P hP))
    have h1 := sum_le_sum_of_subset_of_nonneg (show T ⊆ Z from fun P hP => (hZProp P).2 (one P hP ▸ m1.symm))
      (f := fun P => ((orderOf (φ ^ orbitLength φ Q) / orbitLength (φ ^ orbitLength φ Q) P : ℕ) : ℤ) - 1) fun P _ _ => by
        have pp : Function.IsPeriodicPt (act2 (φ ^ orbitLength φ Q)) (orderOf (φ ^ orbitLength φ Q)) P := by
          rw [Function.IsPeriodicPt, show act2 (φ ^ orbitLength φ Q) = _ from funext (it _), ← Function.iterate_mul]
          exact (it _ P).symm.trans (by rw [pow_mul, pow_orderOf_eq_one]; rfl)
        have := Nat.div_pos (pp.minimalPeriod_le m0) (pp.minimalPeriod_pos m0)
        exact sub_nonneg.2 (by exact_mod_cast this)
    rw [sum_congr rfl fun P hP => by rw [one P hP, Nat.div_one], sum_const, nsmul_eq_mul] at h1
    generalize orderOf (φ ^ orbitLength φ Q) = m at *
    by_contra hc
    have h2 := mul_le_mul_of_nonneg_right (by omega : 2 * (genus2 L K : ℤ) + 3 ≤ T.card) (by omega : (0 : ℤ) ≤ m - 1)
    have h3 := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg h)
    have h4 := mul_nonneg (Int.natCast_nonneg (genus2 L K)) (by omega : (0 : ℤ) ≤ m - 2)
    linarith [(by omega : (2 : ℤ) ≤ m)]
  have card : ((range (orbitLength φ Q)).image fun k => (act2 φ)^[k] Q).card = orbitLength φ Q := by
    rw [card_image_of_injOn (by simpa [orbitLength] using Function.iterate_injOn_Iio_minimalPeriod), card_range]
  have fix : ∀ P ∈ (range (orbitLength φ Q)).image fun k => (act2 φ)^[k] Q, (act2 φ)^[orbitLength φ Q] P = P := fun P hP => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 hP
    exact (Function.isPeriodicPt_minimalPeriod _ Q).apply_iterate k
  refine ⟨card ▸ key _ fix, fun P hP ne => ?_⟩
  have := key (insert P _) (forall_mem_insert _ _ _ |>.2 ⟨Function.iterate_fixed hP _, fix⟩)
  rw [card_insert_of_notMem, card] at this
  · omega
  intro h
  obtain ⟨k, hk, e⟩ := mem_image.1 h
  refine ne ((Function.iterate_fixed hP (orbitLength φ Q - k)).symm.trans ?_)
  rw [← e, ← Function.iterate_add_apply, Nat.sub_add_cancel (mem_range.1 hk).le]
  exact Function.iterate_minimalPeriod

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
