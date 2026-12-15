/- Reading edition
Shows that shifting the argument of the level-M theta series by a scaled period lattice
vector multiplies it by an explicit nonzero exponential factor, giving quasi-periodicity
of the transformed theta map.
-/

module

public import P.AbelianHeights.T.TwistedThetaModelInterfaces
import P.AbelianHeights.T.ThetaLatticeTranslation

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

private lemma scaledLatticeVector_eq_scaled_point {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (p q : Fin g → ℤ) :
    scaledLatticeVector τ M p q =
      periodVector2 τ (fun j => (M : ℤ) * q j) (fun j => (M : ℤ) * p j) := by
  funext j
  simp only [scaledLatticeVector, periodVector2, Pi.add_apply, Int.cast_mul, Int.cast_natCast]
  ring

private lemma thetaSeries_add_scaledLatticeVector {g M : ℕ} (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (u : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : ThetaCharacteristic g M) :
    thetaSeries M τ (u + scaledLatticeVector τ M p q) c =
      exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
            τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
          2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)) *
        thetaSeries M τ u c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [scaledLatticeVector_eq_scaled_point, theta_translation_formula g M τ u _ _ c hτ]
  congr 1
  set k : ℤ := ∑ j, ((c.1 j : ℕ) : ℤ) * p j - ∑ j, q j * ((c.2 j : ℕ) : ℤ) with hk
  have h₁ : ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ fun j => u j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u) + ∑ j, (q j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h₂ : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (p j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  conv_rhs => rw [← mul_one (exp _), ← exp_int_mul_two_pi_mul_I k]
  rw [← exp_add, h₁, h₂, hk]
  congr 1
  push_cast
  ring

end ArithmeticCore.AbelianHeights2

end

public section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

theorem theta_transform_quasi_periodic : thetaQuasiPeriodicity := by
  intro g M τ σ ε hM hτ u p q
  refine ⟨exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
      2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)), exp_ne_zero _, ?_⟩
  funext c
  simp only [twistedThetaVector, Pi.smul_apply, smul_eq_mul]
  rw [thetaSeries_add_scaledLatticeVector hM hτ.1, mul_left_comm]

end ArithmeticCore.AbelianHeights2

end
