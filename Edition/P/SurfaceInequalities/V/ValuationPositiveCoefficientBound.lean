/- Reading edition
Proves an implication between two unnamed estimate properties for polynomials built from
coefficient data. The argument begins by checking that a valuation of a nonzero element is
strictly positive.
-/

import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem coeff_valuation_estimate_holds : GaussNormLagrangeStep := by
  intro hStep k _ β L Λ p c e t hL hΛ hp he ht
  have hρ : (0 : ℝ) < β e := by exact_mod_cast (Valuation.pos_iff β).mpr he
  have P := hStep k β c _ hρ
  have nat (n : ℕ) : β (n : k) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih => exact_mod_cast β.map_add_le ih (by simp : β (1 : k) ≤ 1)
  have unit (n : ℕ) (h0 : 0 < n) (h : n ≤ L) : β (n : k) = 1 := by
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h0 h
    rw [hj, Nat.cast_mul, map_mul] at hL
    exact le_antisymm (nat n) (hL.ge.trans (mul_le_of_le_one_right' (nat j)))
  have diff (l l' : ℕ) (hl : l ∈ Λ) (hl' : l' ∈ Λ) (h : l ≠ l') : β (c + l * e - (c + l' * e)) = β e := by
    have h1 := hΛ l hl
    have h2 := hΛ l' hl'
    rcases lt_or_gt_of_ne h with h | h
    · rw [Valuation.map_sub_swap, add_sub_add_left_eq_sub, ← sub_mul, ← Nat.cast_sub h.le, map_mul,
        unit _ (by omega) (by omega), one_mul]
    · rw [add_sub_add_left_eq_sub, ← sub_mul, ← Nat.cast_sub h.le, map_mul, unit _ (by omega) (by omega), one_mul]
  have inj : Set.InjOn (fun l : ℕ => c + l * e) Λ := fun l hl l' hl' h => by
    by_contra hNonzero
    have := diff l l' hl hl' hNonzero
    simp only at h
    rw [h, sub_self, map_zero] at this
    exact he ((Valuation.zero_iff β).mp this.symm)
  have hBudgetNonneg (q) : 0 ≤ taylorGaussNorm (valuationReal β) q c (β e) := le_trans (by positivity) (P.coeff q 0)
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hp)
  have t0 : 0 ≤ t := le_trans (NNReal.coe_nonneg _) (ht l₀ hl₀)
  have hb (l) (hl : l ∈ Λ) : taylorGaussNorm (valuationReal β) (Lagrange.basis Λ (fun l : ℕ => c + l * e) l) c (β e) ≤ 1 := by
    refine Finset.prod_induction _ (fun q => taylorGaussNorm (valuationReal β) q c (β e) ≤ 1) (fun a b ha hb => ?_) ?_ fun j hj => ?_
    · rw [P.mul]
      exact mul_le_one₀ ha (hBudgetNonneg _) hb
    · simpa using (P.const 1).le
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hj
      rw [Lagrange.basisDivisor, P.mul, P.const, P.lin, map_inv₀, diff l j hl h2 h1.symm, sub_add_cancel_left,
        Valuation.map_neg, map_mul, max_eq_left (by exact_mod_cast mul_le_of_le_one_left' (nat j))]
      push_cast
      rw [inv_mul_cancel₀ hρ.ne']
  rw [Lagrange.eq_interpolate (f := p) inj (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hp)),
    Lagrange.interpolate_apply]
  refine Finset.sum_induction _ (fun q => taylorGaussNorm (valuationReal β) q c (β e) ≤ t) (fun a b ha hb => (P.add a b).trans (max_le ha hb))
    (by rw [(P.zero 0).mpr rfl]; exact t0) fun l hl => ?_
  rw [P.mul, P.const]
  exact (mul_le_mul (ht l hl) (hb l hl) (hBudgetNonneg _) t0).trans (mul_one t).le

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
