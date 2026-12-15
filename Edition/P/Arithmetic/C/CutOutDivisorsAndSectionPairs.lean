/- Reading edition
Defines lowering a divisor by two at each point of a finite set and uses Riemann–Roch
dimension gaps to find sections with exact pole orders that approximate prescribed values.
-/

import P.Arithmetic.E.ExactValuationPointLemmas

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V Module

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F]

def divisorSubTwicePoints (E : Divisor3 k F) (S : Finset (Place2 k F)) : Divisor3 k F := E - 2 • ∑ P ∈ S, point2 P

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem divisor_sub_twice_points_apply (E : Divisor3 k F) (S : Finset (Place2 k F)) (P : Place2 k F) :
    divisorSubTwicePoints E S P = if P ∈ S then E P - 2 else E P := by
  simp only [divisorSubTwicePoints, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem divisor_sub_twice_points_le (E : Divisor3 k F) (S : Finset (Place2 k F)) : divisorSubTwicePoints E S ≤ E := fun P => by
  rw [divisor_sub_twice_points_apply]; split_ifs <;> omega

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem cut_out_degree (E : Divisor3 k F) (S : Finset (Place2 k F)) : (divisorSubTwicePoints E S).degree = E.degree - 2 * S.card := by
  simp [divisorSubTwicePoints, map_sub, map_nsmul, map_sum, Finsupp.degree_single]

theorem not_le_sub_point_of_degree_ge (hIndexJ : Pipeline.LargeDegreeDimensionAndApproximation) {E E' : Divisor3 k F} {P : Place2 k F} (hE : E' P = E P)
    (hd : 2 * (genus2 k F : ℤ) ≤ E'.degree) : ¬ combinedStageValue E' ≤ combinedStageValue (E - point2 P) := fun h => by
  have e : combinedStageValue (E' - point2 P) = combinedStageValue E' := le_antisymm (divisor_space_mono (sub_le_self _ (by simp))) fun x hx => by
    refine mem_riemann_roch_iff_valuation_le.2 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · simpa [Finsupp.sub_apply, hE] using mem_riemann_roch_iff_valuation_le.1 (h hx) Q
    · simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne q] using mem_riemann_roch_iff_valuation_le.1 hx Q
  have r1 := (hIndexJ k F).1 E' (by omega)
  have r2 := (hIndexJ k F).1 (E' - point2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have e' : divisorSpaceDimension (E' - point2 P) = divisorSpaceDimension E' := congrArg (fun V : Submodule k F => finrank k V) e
  rw [e', map_sub, Finsupp.degree_single] at r2
  omega

theorem exists_adjust_exact_on_union {E : Divisor3 k F} {S T : Finset (Place2 k F)} {x : F} (hx : x ∈ combinedStageValue E)
    (hS : ∀ P ∈ S, P.1 x = WithZero.exp (E P)) (hT : ∀ P ∈ T, P ∉ S → ¬ combinedStageValue (divisorSubTwicePoints E S) ≤ combinedStageValue (E - point2 P)) :
    ∃ y ∈ combinedStageValue E, (∀ P ∈ S ∪ T, P.1 y = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y - x) ≤ WithZero.exp (E P - 2) := by
  classical
  set W := (k ∙ x) ⊔ combinedStageValue (divisorSubTwicePoints E S)
  have hW : W ≤ combinedStageValue E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (divisor_space_mono (divisor_sub_twice_points_le E S))
  have exists_idempotent_cut_subalgebra : ∀ P ∈ S, combinedStageValue (divisorSubTwicePoints E S) ≤ combinedStageValue (E - point2 P) := fun P hP => divisor_space_mono fun Q => by
    rw [divisor_sub_twice_points_apply, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : P = Q
    · subst h; simp only [hP, if_true]; omega
    · simp only [h, if_false, sub_zero]; split_ifs <;> omega
  obtain ⟨f, hf, hfe⟩ := exists_simultaneous_valuation_eq hW (S ∪ T) fun P hP c => by
    by_cases h : P ∈ S
    · exact (not_mem_sub_point_iff_exact hx).2 (hS P h) (c (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    · exact hT P ((Finset.mem_union.1 hP).resolve_left h) h (le_sup_right.trans c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases s0 : s = 0
  · subst s0
    refine ⟨_, hW hf, hfe, fun P hP => absurd (exists_idempotent_cut_subalgebra P hP hz) ?_⟩
    have := (not_mem_sub_point_iff_exact (hW hf)).2 (hfe P (Finset.mem_union_left _ hP))
    simpa using this
  refine ⟨s⁻¹ • (s • x + z), Submodule.smul_mem _ _ (hW hf), fun P hP => ?_, fun P hP => ?_⟩
  · rw [Algebra.smul_def, map_mul, P.2.2 _ (inv_ne_zero s0), one_mul]
    exact hfe P hP
  · rw [smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, add_sub_cancel_left, Algebra.smul_def, map_mul,
      P.2.2 _ (inv_ne_zero s0), one_mul]
    have := mem_riemann_roch_iff_valuation_le.1 hz P
    rwa [divisor_sub_twice_points_apply, ite_eq_left_iff.mpr (fun h => absurd hP h)] at this

theorem exists_basepoint_free_pair_with_jets (hIndexJ : Pipeline.LargeDegreeDimensionAndApproximation) {E : Divisor3 k F} {S : Finset (Place2 k F)} {τ : Place2 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus2 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ y₀ ∈ combinedStageValue E, ∃ y₁ ∈ combinedStageValue E, y₀ ≠ 0 ∧ (∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y₀ - τ P) ≤ WithZero.exp (E P - 2) ∧
        P.1 (y₁ - τ P * (1 + P.u)) ≤ WithZero.exp (E P - 2) := by
  have hd : 2 * (genus2 k F : ℤ) ≤ (divisorSubTwicePoints E S).degree := by rw [cut_out_degree]; omega
  have hOutsideSupport2 : ∀ P, P ∉ S → ¬ combinedStageValue (divisorSubTwicePoints E S) ≤ combinedStageValue (E - point2 P) := fun P hP =>
    not_le_sub_point_of_degree_ge hIndexJ (by rw [divisor_sub_twice_points_apply, if_neg hP]) hd
  have lt : ∀ P : Place2 k F, WithZero.exp (E P - 2) < WithZero.exp (E P) := fun P => WithZero.exp_lt_exp.2 (by omega)
  have hBoundedExists : ∀ a : Place2 k F → F, (∀ P ∈ S, P.1 (a P) ≤ WithZero.exp (E P)) →
      ∃ x ∈ combinedStageValue E, ∀ P ∈ S, P.1 (x - a P) ≤ WithZero.exp (E P - 2) := by
    intro a ha
    have hα : (fun P => if P ∈ S then a P else 0) ∈ boundedAdeleSpace E := fun P => by
      by_cases h : P ∈ S
      · simpa [h] using ha P h
      · simp [h]
    obtain ⟨x, hx, h⟩ := (hIndexJ k F).2 E (divisorSubTwicePoints E S) (divisor_sub_twice_points_le E S) (by omega) _ hα
    refine ⟨x, hx, fun P hP => ?_⟩
    have h' : P.1 ((fun P => if P ∈ S then a P else 0) P - x) ≤ WithZero.exp (divisorSubTwicePoints E S P) := h P
    rw [Valuation.map_sub_swap]
    simpa [hP, divisor_sub_twice_points_apply] using h'
  have u1 : ∀ P : Place2 k F, P.1 (1 + P.u) = 1 := fun P =>
    Valuation.map_one_add_of_lt _ (by rw [P.uniformizer_spec.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  obtain ⟨x₀, hx₀, j₀⟩ := hBoundedExists τ fun P hP => (hτ P hP).le
  obtain ⟨x₁, hx₁, j₁⟩ := hBoundedExists (fun P => τ P * (1 + P.u)) fun P hP => by rw [map_mul, u1, mul_one, hτ P hP]
  have e₀ : ∀ P ∈ S, P.1 x₀ = WithZero.exp (E P) := fun P hP => by
    rw [← hτ P hP]; exact Valuation.map_eq_of_sub_lt _ ((j₀ P hP).trans_lt (by rw [hτ P hP]; exact lt P))
  have e₁ : ∀ P ∈ S, P.1 x₁ = WithZero.exp (E P) := fun P hP => by
    have : P.1 (τ P * (1 + P.u)) = WithZero.exp (E P) := by rw [map_mul, u1, mul_one, hτ P hP]
    rw [← this]; exact Valuation.map_eq_of_sub_lt _ ((j₁ P hP).trans_lt (by rw [this]; exact lt P))
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y₀, hy₀, f₀, g₀⟩ := exists_adjust_exact_on_union (T := {P₀}) hx₀ e₀ fun P hP h => by
    rw [Finset.mem_singleton] at hP; subst hP; exact hOutsideSupport2 _ h
  have hY0NeZero : y₀ ≠ 0 := ne_zero_of_val_eq_exp (f₀ P₀ (by simp))
  have hFiniteBad : {P : Place2 k F | P.1 y₀ ≠ WithZero.exp (E P)}.Finite := ((finite_valuation_ne_one3 hY0NeZero).union E.support.finite_toSet).subset
    fun P h => by
      by_contra c
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff] at c
      exact h (by rw [c.1, c.2, WithZero.exp_zero])
  obtain ⟨y₁, hy₁, f₁, g₁⟩ := exists_adjust_exact_on_union (T := hFiniteBad.toFinset) hx₁ e₁ fun P _ h => hOutsideSupport2 P h
  refine ⟨y₀, hy₀, y₁, hy₁, hY0NeZero, fun P => ?_, fun P hP => ⟨?_, ?_⟩⟩
  · by_cases h : P.1 y₀ = WithZero.exp (E P)
    · exact .inl h
    · exact .inr (f₁ P (Finset.mem_union_right _ (by simpa using h)))
  · rw [show y₀ - τ P = (y₀ - x₀) + (x₀ - τ P) by ring]
    exact Valuation.map_add_le _ (g₀ P hP) (j₀ P hP)
  · rw [show y₁ - τ P * (1 + P.u) = (y₁ - x₁) + (x₁ - τ P * (1 + P.u)) by ring]
    exact Valuation.map_add_le _ (g₁ P hP) (j₁ P hP)

end ArithmeticCore.Pipeline.NodalParameterChange
