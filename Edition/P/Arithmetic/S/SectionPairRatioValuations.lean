/- Reading edition
Studies two sections whose pole orders are jointly exact everywhere, showing their ratio
is transcendental and computing valuations and residues of the linear combinations y1 −
a·y0.
-/

import P.Arithmetic.E.ExactValuationPointLemmas

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [hasGraphSizeBound k F]
variable {E : Divisor3 k F} {y₀ y₁ : F}

theorem transcendental_ratio_of_exact_cover (hyNe3 : y₀ ≠ 0) (hValEqExpOr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P))
    (hE : 0 < E.degree) : Transcendental k (y₁ / y₀) := by
  rw [transcendental_iff_not_constant]
  rintro ⟨c, hc⟩
  have e : y₁ = algebraMap k F c * y₀ := by rw [hc, div_mul_cancel₀ _ hyNe3]
  have h : ∀ P : Place2 k F, P.1 y₀ = WithZero.exp (E P) := fun P => by
    rcases hValEqExpOr P with h | h
    · exact h
    · rcases eq_or_ne c 0 with rfl | c0
      · simp only [e, map_zero, zero_mul] at h; exact absurd h.symm WithZero.exp_ne_zero
      · rwa [e, map_mul, P.2.2 c c0, one_mul] at h
  have d : principalDivisorOfFunction k y₀ = -E := Finsupp.ext fun P => by rw [principal_divisor_apply, order_eq_neg_of_val_eq_exp (h P), Finsupp.neg_apply]
  have := degree_principal_divisor (k := k) y₀
  rw [d, map_neg] at this
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem sub_smul_eq_mul_ratio_sub (hyNe3 : y₀ ≠ 0) (a : k) : y₁ - a • y₀ = y₀ * (y₁ / y₀ - algebraMap k F a) := by
  rw [Algebra.smul_def]; field_simp

theorem val_sub_smul_eq_of_exact (hy₀ : y₀ ∈ combinedStageValue E) {P : Place2 k F} (h : P.1 y₀ ≠ WithZero.exp (E P))
    (h1 : P.1 y₁ = WithZero.exp (E P)) (a : k) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  rw [← h1]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, Algebra.smul_def, map_mul, h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_constant_le_one P a)) (lt_of_le_of_ne (mem_riemann_roch_iff_valuation_le.1 hy₀ P) h)

theorem order_sub_smul_add_divisor_le_one (hy₀ : y₀ ∈ combinedStageValue E) (hyNe3 : y₀ ≠ 0)
    (hValEqExpOr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) (hg : Transcendental k (y₁ / y₀))
    {a : k} (hSecondJointEqOne : ∀ P : Place2 k F, P.1 (y₁ / y₀ - algebraMap k F a) < 1 → P.ord2 (y₁ / y₀ - algebraMap k F a) = 1)
    (P : Place2 k F) : P.ord2 (y₁ - a • y₀) + E P ≤ 1 := by
  have ga : y₁ / y₀ - algebraMap k F a ≠ 0 := fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · rw [sub_smul_eq_mul_ratio_sub hyNe3, P.order_mul3 hyNe3 ga, order_eq_neg_of_val_eq_exp h]
    by_cases h' : P.1 (y₁ / y₀ - algebraMap k F a) < 1
    · rw [hSecondJointEqOne P h']; omega
    · have := (P.order_pos_iff_valuation_lt_one ga).not.2 h'; omega
  · rw [order_eq_neg_of_val_eq_exp (val_sub_smul_eq_of_exact hy₀ h ((hValEqExpOr P).resolve_left h) a)]; omega

theorem exact_val_of_two_distinct_shifts (hy₀ : y₀ ∈ combinedStageValue E) (hy₁ : y₁ ∈ combinedStageValue E) (hyNe3 : y₀ ≠ 0)
    (hValEqExpOr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) {α β : k} (hαβ : α ≠ β)
    (P : Place2 k F) : P.1 (y₁ - α • y₀) = WithZero.exp (E P) ∨ P.1 (y₁ - β • y₀) = WithZero.exp (E P) := by
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · have g1 : P.1 (y₁ / y₀) ≤ 1 := by
      rw [map_div₀, h, div_le_one₀ WithZero.exp_pos]; exact mem_riemann_roch_iff_valuation_le.1 hy₁ P
    have hValLeOne : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≤ 1 := fun a => Valuation.map_sub_le _ g1 (valuation_constant_le_one P a)
    rw [sub_smul_eq_mul_ratio_sub hyNe3, sub_smul_eq_mul_ratio_sub hyNe3, map_mul, map_mul, h]
    by_contra c
    simp only [not_or] at c
    have l : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≠ 1 → P.1 (y₁ / y₀ - algebraMap k F a) < 1 :=
      fun a h' => lt_of_le_of_ne (hValLeOne a) h'
    have lα := l α fun e => c.1 (by rw [e, mul_one])
    have hValLt := l β fun e => c.2 (by rw [e, mul_one])
    have := Valuation.map_sub_lt _ hValLt lα
    rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 hαβ)] at this
    exact lt_irrefl _ this
  · exact .inl (val_sub_smul_eq_of_exact hy₀ h ((hValEqExpOr P).resolve_left h) α)

section hCombination4
variable {P : Place2 k F} {τ : F} (hτ : P.1 τ = WithZero.exp (E P))
  (j₀ : P.1 (y₀ - τ) ≤ WithZero.exp (E P - 2)) (j₁ : P.1 (y₁ - τ * (1 + P.u)) ≤ WithZero.exp (E P - 2))
include hτ j₀ j₁

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem val_shift_sub_tau_le (a : k) : P.1 (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) ≤ WithZero.exp (E P - 1) := by
  have le : WithZero.exp (E P - 2) ≤ WithZero.exp (E P - 1) := WithZero.exp_le_exp.2 (by omega)
  rw [show y₁ - a • y₀ - algebraMap k F (1 - a) * τ = (y₁ - τ * (1 + P.u)) - a • (y₀ - τ) + τ * P.u by
    simp only [Algebra.smul_def, map_sub, map_one]; ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ (j₁.trans le) ?_) ?_
  · rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (valuation_constant_le_one P a)).trans (j₀.trans le)
  · rw [map_mul, hτ, P.uniformizer_spec.1, ← WithZero.exp_add]; exact le_of_eq (congrArg WithZero.exp (by omega))

theorem val_sub_smul_eq_of_ne_one {a : k} (ha : a ≠ 1) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  have e : P.1 (algebraMap k F (1 - a) * τ) = WithZero.exp (E P) := by
    rw [map_mul, P.2.2 _ (sub_ne_zero.2 ha.symm), one_mul, hτ]
  rw [← e]
  exact Valuation.map_eq_of_sub_lt _ ((val_shift_sub_tau_le hτ j₀ j₁ a).trans_lt
    (by rw [e]; exact WithZero.exp_lt_exp.2 (by omega)))

omit [hasGraphSizeBound k F] in
theorem residue_ratio_div_tau_eq (a : k) : P.ev ((y₁ - a • y₀) / τ) = 1 - a := by
  have hTauNe : τ ≠ 0 := ne_zero_of_val_eq_exp hτ
  refine P.ev_eq_of_residue ?_
  rw [show (y₁ - a • y₀) / τ - algebraMap k F (1 - a) = (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) / τ by
    field_simp, map_div₀, hτ, div_lt_one₀ WithZero.exp_pos]
  exact (val_shift_sub_tau_le hτ j₀ j₁ a).trans_lt (WithZero.exp_lt_exp.2 (by omega))

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem val_sub_eq_exp_pred : P.1 (y₁ - y₀) = WithZero.exp (E P - 1) := by
  have e : P.1 (τ * P.u) = WithZero.exp (E P - 1) := by
    rw [map_mul, hτ, P.uniformizer_spec.1, ← WithZero.exp_add]; exact congrArg WithZero.exp (by omega)
  rw [← e]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [show y₁ - y₀ - τ * P.u = (y₁ - τ * (1 + P.u)) - (y₀ - τ) by ring, e]
  exact (Valuation.map_sub_le _ j₁ j₀).trans_lt (WithZero.exp_lt_exp.2 (by omega))

theorem order_ratio_shift_sub_const_eq_one {α β : k} (hα : α ≠ 1) (hαβ : α ≠ β) :
    P.ord2 ((y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α))) = 1 := by
  have z0 : y₁ - α • y₀ ≠ 0 := ne_zero_of_val_eq_exp (val_sub_smul_eq_of_ne_one hτ j₀ j₁ hα)
  have hc : (1 - β) / (1 - α) * (1 - α) = 1 - β := div_mul_cancel₀ _ (sub_ne_zero.2 hα.symm)
  have hc' : algebraMap k F ((1 - β) / (1 - α)) * (1 - algebraMap k F α) = 1 - algebraMap k F β := by
    rw [← map_one (algebraMap k F), ← map_sub, ← map_sub, ← map_mul, hc]
  have c1 : (1 : k) - (1 - β) / (1 - α) ≠ 0 := by
    intro h
    rw [sub_eq_zero, eq_div_iff (sub_ne_zero.2 hα.symm), one_mul] at h
    exact hαβ (sub_right_injective h)
  rw [show (y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α)) =
      algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀) by
    rw [eq_div_iff z0, sub_mul, div_mul_cancel₀ _ z0]
    simp only [Algebra.smul_def, map_sub, map_one]
    linear_combination (-y₀) * hc']
  have v : P.1 (algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀)) = WithZero.exp (-1) := by
    rw [map_div₀, map_mul, P.2.2 _ c1, one_mul, val_sub_eq_exp_pred hτ j₀ j₁, val_sub_smul_eq_of_ne_one hτ j₀ j₁ hα, ← WithZero.exp_sub]
    exact congrArg WithZero.exp (by omega)
  rw [order_eq_neg_of_val_eq_exp v, neg_neg]

end hCombination4

end ArithmeticCore.Pipeline.NodalParameterChange
