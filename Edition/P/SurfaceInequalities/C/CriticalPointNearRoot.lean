/- Reading edition
Proves that for two distinct roots of a polynomial over an algebraically closed
characteristic zero field, some derivative root lies close to one, up to a factorial loss,
by contradiction.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.CriticalPointBound

open Polynomial
open scoped NNReal

variable {E : Type} [Field E]

theorem valuation_nat_cast_le_one14 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_factorial_le_nat_cast (w : Valuation E ℝ≥0) {i N : ℕ} (h0 : 0 < i) (hi : i ≤ N) :
    w (N.factorial : E) ≤ w (i : E) := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial h0 hi
  rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (by positivity) (valuation_nat_cast_le_one14 w m)

theorem taylor_derivative (r : E) (f : E[X]) : taylor r (derivative f) = derivative (taylor r f) := by
  rw [taylor_apply, taylor_apply, derivative_comp]
  simp

theorem gauss_norm_multiset_prod {β : Valuation E ℝ≥0} {c : E} {ρ : ℝ} (hS : GaussNormProperties β c ρ) (s : Multiset E[X]) :
    taylorGaussNorm (valuationReal β) s.prod c ρ = (s.map fun p => taylorGaussNorm (valuationReal β) p c ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hS.const 1
  | cons p s ih => rw [Multiset.prod_cons, hS.mul, ih, Multiset.map_cons, Multiset.prod_cons]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.CriticalPointBound

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Polynomial CriticalPointBound
open scoped NNReal

theorem critical_point_proof : CriticalPointStep := by
  classical
  intro hP E _ _ _ w f N α α' hf hN hα hα' hDistLt
  by_contra hcon
  push Not at hcon
  set f' := derivative f with hf'
  have hr0 : 0 < w (α - α') := (Valuation.pos_iff w).2 (sub_ne_zero.2 hDistLt)
  have hx0 : 0 < w (N.factorial : E) :=
    (Valuation.pos_iff w).2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  have hRootsFar : ∀ a, f'.IsRoot a → w (α - α') < w (N.factorial : E) * w (α - a) := hcon
  have hnα : ¬f'.IsRoot α := fun h => by
    have := hRootsFar α h
    simp at this
  have hfNe : f' ≠ 0 := fun h => hnα (by simp [h])
  set r : ℝ := ((w (α - α') : ℝ≥0) : ℝ) with hr
  set x : ℝ := ((w (N.factorial : E) : ℝ≥0) : ℝ) with hx
  have hrPos : 0 < r := by exact_mod_cast hr0
  have hxPos : 0 < x := by exact_mod_cast hx0
  have hx1 : x ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one14 w N.factorial
  obtain ⟨ρ, hρ, hRhoLeDist⟩ : ∃ ρ : ℝ, r < x * ρ ∧ ∀ a, f'.IsRoot a → ρ ≤ w (α - a) := by
    by_cases hS : f'.roots.toFinset.Nonempty
    · obtain ⟨a, ha, hMinRoot⟩ := f'.roots.toFinset.exists_mem_eq_inf' hS (fun a => (w (α - a) : ℝ))
      refine ⟨f'.roots.toFinset.inf' hS (fun a => (w (α - a) : ℝ)), ?_, fun b hb => ?_⟩
      · rw [hMinRoot]
        have := hRootsFar a ((mem_roots hfNe).1 (Multiset.mem_toFinset.1 ha))
        exact_mod_cast this
      · exact Finset.inf'_le _ (Multiset.mem_toFinset.2 ((mem_roots hfNe).2 hb))
    · refine ⟨r / x + 1, ?_, fun b hb => absurd ⟨b, Multiset.mem_toFinset.2 ((mem_roots hfNe).2 hb)⟩ hS⟩
      rw [mul_add, mul_div_cancel₀ _ hxPos.ne', mul_one]
      linarith
  have hRhoPos : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hS := hP E w α ρ hRhoPos
  set a0 : ℝ := ((w (f'.eval α) : ℝ≥0) : ℝ) with ha0
  have ha0Pos : 0 < a0 := by
    have : 0 < w (f'.eval α) := (Valuation.pos_iff w).2 hnα
    exact_mod_cast this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f') IsAlgClosed.card_roots_eq_natDegree
  have hg : taylorGaussNorm (valuationReal w) f' α ρ = a0 := by
    rw [ha0]
    conv_lhs => rw [← hsplit]
    conv_rhs => rw [← hsplit]
    rw [hS.mul, hS.const, gauss_norm_multiset_prod hS, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, map_mul, NNReal.coe_mul]
    congr 1
    rw [map_multiset_prod, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply]
    rw [hS.lin, max_eq_right (hRhoLeDist a ((mem_roots hfNe).1 ha))]
    simp
  have hCoeffBound : ∀ j, (w ((taylor α f').coeff j) : ℝ) * ρ ^ j ≤ a0 := fun j => hg ▸ hS.coeff f' j
  set g := taylor α f with hgTaylor
  set T := α' - α with hT
  have hValT : (w T : ℝ) = r := by rw [hr, hT, Valuation.map_sub_swap]
  have hgn : g.natDegree < g.natDegree + 2 := by omega
  have heval : g.eval T = 0 := by
    rw [hgTaylor, taylor_eval, hT, sub_add_cancel]
    exact hα'
  rw [eval_eq_sum_range' hgn, Finset.sum_range_succ', Finset.sum_range_succ'] at heval
  have hg0 : g.coeff 0 = 0 := by rw [hgTaylor, taylor_coeff_zero]; exact hα
  have hg1 : g.coeff 1 = f'.eval α := by rw [hgTaylor, taylor_coeff_one]
  rw [hg0, zero_mul, add_zero, pow_one, hg1] at heval
  have hsum : (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) =
      -(f'.eval α * T) := eq_neg_of_add_eq_zero_left heval
  have hlt : w (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) <
      w (f'.eval α * T) := by
    refine w.map_sum_lt ?_ fun i _ => ?_
    · exact ((Valuation.pos_iff w).2 (mul_ne_zero hnα (sub_ne_zero.2 hDistLt.symm))).ne'
    rw [map_mul, map_mul, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_pow, hValT]
    by_cases hi : i + 2 ≤ N
    ·
      have hrel : g.coeff (i + 2) * ((i + 2 : ℕ) : E) = (taylor α f').coeff (i + 1) := by
        rw [hf', taylor_derivative, coeff_derivative, ← hgTaylor]
        push_cast
        ring_nf
      set b : ℝ := ((w ((taylor α f').coeff (i + 1)) : ℝ≥0) : ℝ) with hb
      set c : ℝ := ((w (g.coeff (i + 2)) : ℝ≥0) : ℝ) with hc
      set wi : ℝ := ((w ((i + 2 : ℕ) : E) : ℝ≥0) : ℝ) with hwi
      have hbc : c * wi = b := by
        rw [hc, hwi, hb, ← NNReal.coe_mul, ← map_mul, hrel]
      have hXLeWi : x ≤ wi := by exact_mod_cast valuation_factorial_le_nat_cast w (by omega) hi
      have hc0 : 0 ≤ c := NNReal.coe_nonneg _
      have hbNonneg : 0 ≤ b := NNReal.coe_nonneg _
      have hCoeffSuccBound : b * ρ ^ (i + 1) ≤ a0 := hCoeffBound (i + 1)
      have hRatioNonneg : 0 ≤ r / ρ := div_nonneg hrPos.le hRhoPos.le
      have hRatioLtX : r / ρ < x := by rw [div_lt_iff₀ hRhoPos]; linarith
      have hRatioLeOne : r / ρ ≤ 1 := (hRatioLtX.trans_le hx1).le
      have hRatioPowLe : (r / ρ) ^ (i + 1) ≤ r / ρ := pow_le_of_le_one hRatioNonneg hRatioLeOne (by omega)
      have hSplitPow : b * r ^ (i + 1) = b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hRhoPos _).ne']
      have hTermLt : b * r ^ (i + 1) < a0 * x := by
        rw [hSplitPow]
        calc b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) ≤ a0 * (r / ρ) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right hCoeffSuccBound (pow_nonneg hRatioNonneg _)
          _ ≤ a0 * (r / ρ) := mul_le_mul_of_nonneg_left hRatioPowLe ha0Pos.le
          _ < a0 * x := mul_lt_mul_of_pos_left hRatioLtX ha0Pos
      have hwiPos : 0 < wi := hxPos.trans_le hXLeWi
      have key : c * r ^ (i + 1 + 1) * wi < a0 * r * wi := by
        calc c * r ^ (i + 1 + 1) * wi = b * r ^ (i + 1) * r := by rw [← hbc]; ring
          _ < a0 * x * r := mul_lt_mul_of_pos_right hTermLt hrPos
          _ ≤ a0 * r * wi := by
            have := mul_le_mul_of_nonneg_left hXLeWi (mul_nonneg ha0Pos.le hrPos.le)
            linarith
      exact lt_of_mul_lt_mul_right key hwiPos.le
    · have hz : g.coeff (i + 1 + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hgTaylor, natDegree_taylor]
        omega
      rw [hz, map_zero, NNReal.coe_zero, zero_mul]
      exact mul_pos ha0Pos hrPos
  rw [hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
