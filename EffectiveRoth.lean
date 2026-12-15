import EffectiveRoth.Basic
import EffectiveRoth.Homogenize
import EffectiveRoth.Approximation
import EffectiveRoth.Exponents
import EffectiveRoth.CoordChange
import EffectiveRoth.ShearChoice
import EffectiveRoth.PositiveReduction

/-!
# Effective Roth's Theorem from Binary Form Bounds

Reading edition of project 11, `P.M45653` (lines 6–15), `Statements.EffectiveRoth`
(lines 12–25), and the coordinate-change reduction in `P.M69746`, `P.M38082`, and `P.M11173`.
Re-exports the standalone Effective Roth modules and proves the top-level reductions from
`BinaryFormFamilyBound C` (and from `PositiveInputBound` on sheared positive coprime inputs
with `F(1, 0) ≠ 0`) to the public statement `EffectiveRothStatement`.
-/

namespace EffectiveRothReading

-- Project 11 · P.M45653 · lines 9–15 · adapted
/-- Top-level reduction from any binary-form family bound `BinaryFormFamilyBound C`
satisfying `rothCutoff C d n ≤ publicRothCutoff d n` for `2 ≤ d` to the public
Effective Roth statement `EffectiveRothStatement`. -/
theorem effective_roth_of_binary_form_family (C : ℕ → ℕ → ℕ → ℕ)
    (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  intro n f hf hirr α hα x y hy hLog
  have hRoth := roth_family_of_binary_form_family C hC f.natDegree n hf f rfl hirr α hα x y hy
  apply hRoth
  have hCut : (rothCutoff C f.natDegree n : ℝ) ≤ publicRothCutoff f.natDegree n := by
    exact_mod_cast hBound f.natDegree n hf
  have hNorm : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible rfl hf hirr
  have hFactor : 0 ≤ 1 + Real.log (polyNorm f) :=
    add_nonneg zero_le_one (Real.log_nonneg hNorm)
  exact le_trans (mul_le_mul_of_nonneg_right hCut hFactor) hLog

/-- End-to-end reduction from `PositiveInputBound` (for squarefree binary forms with `F(1, 0) ≠ 0`
and positive coprime inputs within factor `d + 2`) to the public `EffectiveRothStatement`. -/
theorem effective_roth_of_positive_input_family (C : ℕ → ℕ → ℕ → ℕ)
    (hPos : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
      1 / ((t : ℝ) + 1) ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ,
      IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d (κ + 1 / ((t : ℝ) + 1)) (C n d t) F)
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      rothCutoff (fun m e t => shearCutoff (C m e t) e) d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  refine effective_roth_of_binary_form_family (fun m e t => shearCutoff (C m e t) e) ?_ hBound
  intro n d t hn hd κ hκ hβ F hF
  have hShear :=
    binary_form_of_positive_inputs d (C n d t) (κ + 1 / ((t : ℝ) + 1)) hd
      (hPos n d t hn hd κ hκ hβ) F hF
  intro x y hxy hne hlog
  have h := hShear x y hxy hne hlog
  have heq : (d : ℝ) - κ - 1 / ((t : ℝ) + 1) = (d : ℝ) - (κ + 1 / ((t : ℝ) + 1)) - 0 := by ring
  rw [heq]
  exact h

end EffectiveRothReading
