/- Reading edition
Constructs a nonzero integral combination of two algebraic integers with explicit
archimedean bounds on the combination and its second coefficient under an ideal norm
bound.
-/

import P.NumberFields.B.BoundedIntegralFractionRepresentation
import P.NumberFields.P.PrincipalIdealRemainderBound

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_small_integral_combination (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * idealApproximationConstant F) ^ finrank ℚ F) :
    ∃ m₀ u₁ secondVolume : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + secondVolume * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * idealApproximationConstant F ^ 2 ∧ w (secondVolume : F) ≤ idealApproximationConstant F * w (x : F) := by
  classical
  have hμ : 0 < idealApproximationConstant F := lt_of_lt_of_le two_pos two_le_ideal_approximation_constant
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have hProb : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := small_ideal_element_of_approximation F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * idealApproximationConstant F)
    hProb (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, hWeightLeFour⟩ := principal_ideal_approximation F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, hWeightLeFour w⟩⟩
  have := (hb w).2
  have e : (3 * idealApproximationConstant F * (3 * idealApproximationConstant F)) = 9 * idealApproximationConstant F ^ 2 := by ring
  rw [e] at this
  exact this

end ArithmeticCore.NumberFields
