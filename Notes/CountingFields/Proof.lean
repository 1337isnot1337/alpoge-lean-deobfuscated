import Statements.ClassGroupsAndFields

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CountingFields

open NumberField Module
open ClassGroupsAndFields.CountingFields
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- A bound `n ≤ C * X ^ e` survives enlarging the exponent when `0 ≤ C` and `1 ≤ X`. -/
theorem bound_mono_exponent {n C X e f : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hef : e ≤ f) (hn : n ≤ C * X ^ e) : n ≤ C * X ^ f :=
  -- `X ^ e ≤ X ^ f` because the base is at least `1`; then scale by `C ≥ 0`.
  hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hef) hC)

/-- For every degree `d` and every `ε > 0` there is one constant `C` such that, for all
`X ≥ 1`:
* the degree-`d` fields with `|disc| ≤ X` form a finite set with at most
  `C * X ^ (1 + ε)` elements;
* for each `a > 0`, the degree-`d` fields with `|disc| ≤ X` whose nonzero indices are all
  at least `a` form a finite set with at most `C * X ^ (1/a + ε)` elements. -/
theorem nearlyLinear_and_malleUpper (cl : ClassGroupsAndFields.Statement)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ X : ℝ, 1 ≤ X →
        Set.Finite {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ∧
        (Set.ncard {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} : ℝ)
          ≤ C * X ^ (1 + ε)) ∧
      (∀ a : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
        Set.Finite {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, index K σ = 0 ∨ a ≤ index K σ} ∧
        (Set.ncard {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, index K σ = 0 ∨ a ≤ index K σ} : ℝ)
          ≤ C * X ^ (1 / (a : ℝ) + ε)) := by
  -- Only the five-exponential half of the statement is used.
  obtain ⟨hFive, -⟩ := cl
  -- From it, keep the nearly linear and the Malle-type counts.
  obtain ⟨-, -, hNL, hMalle, -⟩ := hFive
  -- One parameter `g` with `1 / (g + 1) < ε`, chosen once for both bounds.
  obtain ⟨g, hg⟩ := exists_nat_one_div_lt hε
  refine ⟨(fiveExponentialsConstant d g : ℝ), Nat.cast_nonneg _, ?_, ?_⟩
  · intro X hX
    obtain ⟨hfin, hcard⟩ := hNL d g X hX
    exact ⟨hfin, bound_mono_exponent (Nat.cast_nonneg _) hX (by linarith) hcard⟩
  · intro a ha X hX
    obtain ⟨hfin, hcard⟩ := hMalle d a g ha X hX
    exact ⟨hfin, bound_mono_exponent (Nat.cast_nonneg _) hX (by linarith) hcard⟩

end CountingFields

end
