/- Reading edition
Shows the root-of-unity twist factors attached to theta characteristics have complex norm
one, that scaling by one fixes characteristics, and that the factor at k equal to one is
one.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

private lemma twist_exponent_sum_real_cast {g : ℕ} (M k : ℕ) (c : ThetaCharacteristic g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_twist_factor_eq_one {g : ℕ} (M k : ℕ) (c : ThetaCharacteristic g M) :
    ‖galoisTwistPhase M k c‖ = 1 := by
  rw [galoisTwistPhase, twist_exponent_sum_real_cast]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma shiftIndex_one {g M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) :
    scaleCharacteristic hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [scaleCharacteristic, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma phaseFactor_one {g M : ℕ} (c : ThetaCharacteristic g M) : galoisTwistPhase M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [galoisTwistPhase, h]

theorem twist_factor_properties : TwistPhaseBasicProperties :=
  fun _ _ hM k => ⟨norm_twist_factor_eq_one _ k, shiftIndex_one hM, phaseFactor_one⟩

end ArithmeticCore.AbelianHeights2
