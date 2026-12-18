/- Reading edition
For a refined setup with height at least one, shows the refined scale Z is at least
the stated power of the height. The combined error term is at most twice the height to
the power minus twelve times the square root of height times the index count. The
thresholds produced are zero and one, so no large height assumption is used.
Warning: the plain names `bound5` and `Support2` are a natural parameter and the zero
density data. Suffixes in shared field names such as `depth6` and `hAOne8` carry no
meaning.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ReflectedProfiles

theorem setup_scale_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowExponent upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowExponent bound5 upperExponent), x₀ ≤ Support2.x →
    Support2.x ^ a ≤ R.Z ∧
      Support2.x ^ (-A) * Real.sqrt Support2.N + Support2.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * Support2.x ^ (-12 : ℝ) * Real.sqrt (Support2.x * Support2.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowExponent upperExponent c B => ⟨1, fun Support2 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ Support2.x := hx
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have ha := R.ha0_2
  have hA := R.hAOne8
  have hOneLePow : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
  have hP0 : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hXPowLe : Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.hZLower
    nlinarith
  have hRHundredLe := R.hundred_le
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hXPowLe, ?_⟩
  have hN : (Support2.N : ℝ) ≤ Support2.x * Support2.I := by
    have h1 : (Finset.univ : Finset (Fin Support2.N)).card =
        ∑ b : Fin Support2.I, (Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin Support2.I, ((Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card : ℝ)
        ≤ ∑ _b : Fin Support2.I, Support2.x := Finset.sum_le_sum fun b _ => Support2.card_fiber_le b
      _ = Support2.x * Support2.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt Support2.N ≤ Real.sqrt (Support2.x * Support2.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (Support2.x * Support2.I) with hs
  set t := Real.sqrt (Support2.N : ℝ) with ht
  have htNonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have htMulSelf : t * t = Support2.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ Support2.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : Support2.x ^ (-A) ≤ Support2.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : Support2.x ^ (-A) * t ≤ Support2.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN htNonneg hxm
  have hT' := R.sc'.hundred_le_T
  have hTPos : 0 < R.sc'.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ R.sc'.T := by linarith
  have hWindowExponentNeZero : windowExponent ≠ 0 := by
    rintro rfl
    rw [R.hTPrimeEq, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.hTPrimeEq]
    exact le_self_pow₀ (by linarith) hWindowExponentNeZero
  have hZPos : 0 < R.Z := by linarith
  have hZSqPos : 0 < R.Z ^ 2 := pow_pos hZPos 2
  have hETSqLeInvZSq : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos hTPos _) hZSqPos]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.depth6 := pow_le_pow_right₀ hOneLeT R.hFourLeExponent
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ hZPos.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos hTPos _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.depth6 := by rw [one_mul]; exact h4
  have hNLeTwoThetaBound := Support2.hNLeTwoTheta
  have hOneLeXPow : 1 ≤ Support2.x ^ a := Real.one_le_rpow hx1 ha
  have htLeTwoXPow : t ≤ 2 * Support2.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have hTwoXPowLeScaledZSq : 2 * Support2.x ^ a ≤ Support2.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : Support2.x ^ (-12 : ℝ) * Support2.x ^ (4 * (a + 30)) = Support2.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : Support2.x ^ a ≤ Support2.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * Support2.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * Support2.x ^ a ≤ 100 * Support2.x ^ (4 * (a + 30) - 12) := by linarith
      _ = Support2.x ^ (-12 : ℝ) * (100 * Support2.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ Support2.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (Support2.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ Support2.x ^ (-12 : ℝ) * s := by
    calc (Support2.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ Support2.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left hETSqLeInvZSq (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [htMulSelf]; ring
      _ ≤ s * (Support2.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (htLeTwoXPow.trans hTwoXPowLeScaledZSq) htNonneg hs0) hZSqPos.le
      _ = Support2.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ hZSqPos.ne']; ring
  linarith

end ReflectedProfiles

end ZetaTheory
