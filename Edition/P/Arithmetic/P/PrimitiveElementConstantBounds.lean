/- Reading edition
Bounds cubic and linear expressions in the field degree by the imported primitive element
constant and combines auxiliary hypotheses for the primitive element construction.
-/

module
public import P.Arithmetic.I.IntegralPrimitiveElementHeightInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory NumberField

theorem cubic_le_primitive_element_constant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (importedPrimitiveElementConstant d : ℝ) := by
  unfold importedPrimitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem linear_le_primitive_element_constant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (importedPrimitiveElementConstant d : ℝ) := by
  unfold importedPrimitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem primitive_element_data_of_auxiliary : primitiveElementAssembly := by
  intro hSigmaIntegral hMin hzLarge hCAux7 F _ _ d hd
  have hX : 0 ≤ logDiscriminantScale F := zero_le_one.trans (one_le_log_discriminant_scale F)
  obtain ⟨θ, hdeg, hθ⟩ := hSigmaIntegral F d hd
  obtain ⟨f, hMon, hfd, hRoot5, hind, hCoeffHeight4⟩ := hMin F d θ hd hdeg hθ
  obtain ⟨Δ, hNonzero, hBezout, hDeltaHeight, hCoord⟩ := hzLarge F d θ f hd hMon hfd hRoot5 hind hθ
  choose c hc using hCoord
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have hAdd2 : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c hAdd2
  have hSelection : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hMon
      natDegree_eq2 := hfd
      root := hRoot5
      indep := hind
      hBezout4 := hBezout
      ne := hNonzero
      discHeight3 := le_trans hDeltaHeight (mul_le_mul_of_nonneg_right (cubic_le_primitive_element_constant d) hX)
      coeffHeight4 := hCoeffHeight4
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (linear_le_primitive_element_constant d) hX)
      coord := fun x => by rw [hSelection]; exact hc x
      heightBound3 := fun x a => by
        rw [hSelection]
        exact hCAux7 F d θ f Δ hd hMon hfd hRoot5 hind hθ hNonzero hDeltaHeight x (c x) (hc x) a }

end ArithmeticCore
