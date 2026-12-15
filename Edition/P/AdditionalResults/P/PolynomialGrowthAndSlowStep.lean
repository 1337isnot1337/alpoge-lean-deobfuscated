/- Reading edition
Establishes positivity, monotonicity and polynomial growth of a coordinate invariant, then
finds a step with controlled relative growth under an exponential inequality.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.M.MonomialSpanDimensionGrowth
set_option autoImplicit false

theorem CanonicalHeights2.P.coordinate_growth_and_slow_step : CanonicalHeights2.HilbertFunctionGrowthBounds := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite CanonicalHeights2.Q := Infinite.of_injective (Nat.cast : ℕ → CanonicalHeights2.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, CanonicalHeights2.spanRank2 e y S = Module.finrank CanonicalHeights2.Q (CanonicalHeights2.P.MonomialSpanGrowth.monomialSpan e fun z : S => y z) := fun e => rfl
  have hEval := fun e => CanonicalHeights2.P.MonomialSpanGrowth.monomial_span_finrank_bounds (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN hMem => ?_⟩
  · simp only [hr]
    exact hEval e
  · obtain ⟨i, hi, h⟩ := CanonicalHeights2.P.MonomialSpanGrowth.exists_slow_growth_step2 (fun i => CanonicalHeights2.spanRank2 (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (hEval _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (hEval _).2.2) hMem)
    refine ⟨i, hi, ?_⟩
    have h' : N * CanonicalHeights2.spanRank2 (k₀ + (i + 1) * m) y S ≤ (N + 1) * CanonicalHeights2.spanRank2 (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
