import Statements.EffectiveRidout

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RidoutExamples

open EffectiveRidout.Arithmetic.Roth

/-- Monotonicity in the exponent loss: a Ridout bound with loss `ε₁` implies the
bound with any larger loss `ε₂`, with the same constant `C`.
The only input is that `y ≥ 1`, so `y ^ (-2 - ε₂) ≤ y ^ (-2 - ε₁)`. -/
theorem ridoutBound_mono {d : ℕ} {ε₁ ε₂ C : ℝ} (hε : ε₁ ≤ ε₂)
    (h : RidoutBound d ε₁ C) : RidoutBound d ε₂ C := by
  intro f hdeg hirr α hα S hS x y hx hy hxy hlarge
  -- The bound with the smaller loss, applied to the same data.
  have key := h f hdeg hirr α hα S hS x y hx hy hxy hlarge
  -- A positive integer is at least `1`, so it is at least `1` in `ℝ`.
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by
    have h1 : (1 : ℤ) ≤ y := by omega
    exact_mod_cast h1
  -- A larger loss gives a smaller exponent.
  have hexp : -2 - ε₂ ≤ -2 - ε₁ := by linarith
  calc (y : ℝ) ^ (-2 - ε₂) ≤ (y : ℝ) ^ (-2 - ε₁) :=
        Real.rpow_le_rpow_of_exponent_le hy1 hexp
    _ < _ := key

/-- Effective Ridout for an arbitrary loss `ε > 0`. Some `t` has
`1 / (t + 1) < ε`, and the explicit constant `ridoutExplicit d t` for that `t`
works for loss `ε`. -/
theorem ridout_eps (ef : EffectiveRidout.Statement) {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) < ε ∧
      RidoutBound d ε (ridoutExplicit d t : ℝ) := by
  -- Unfold the hypothesis to its family of bounds for the losses `1 / (t + 1)`.
  have hall : RidoutWith ridoutExplicit := ef
  -- Archimedean step: some `1 / (t + 1)` lies below `ε`.
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  -- Enlarge the loss from `1 / (t + 1)` to `ε`.
  exact ⟨t, ht, ridoutBound_mono ht.le (hall d t hd)⟩

/-- Effective Roth-type consequence (no primes). For algebraic `α` of degree
`d ≥ 2` and any `ε > 0`, some constant `C` works for every such `α`. Every
coprime `x / y` with `x ≠ 0`, `y > 0` and `log y ≥ C * (1 + log ‖f‖)` satisfies
`y ^ (-2 - ε) < |α - x / y|`. -/
theorem effective_roth (ef : EffectiveRidout.Statement) {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ f : Polynomial ℤ, f.natDegree = d →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
        C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
          (y : ℝ) ^ (-2 - ε) < |α - x / y| := by
  obtain ⟨t, -, hB⟩ := ridout_eps ef hd hε
  refine ⟨(ridoutExplicit d t : ℝ), ?_⟩
  intro f hdeg hirr α hα x y hx hy hxy hlarge
  -- With `S = ∅` the prime-log term vanishes ...
  have hlog : logSum (∅ : Finset ℕ) = 0 := by simp [logSum]
  have hlarge' :
      (ridoutExplicit d t : ℝ) *
          (1 + Real.log (coefficientNorm f) + logSum (∅ : Finset ℕ)) ≤ Real.log y := by
    rw [hlog, add_zero]
    exact hlarge
  have key := hB f hdeg hirr α hα ∅ (by simp) x y hx hy hxy hlarge'
  -- ... and the empty product of `p`-adic factors is `1`.
  rw [Finset.prod_empty, mul_one] at key
  exact key

end RidoutExamples

end
