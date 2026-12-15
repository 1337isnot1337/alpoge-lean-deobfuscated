/- Reading edition
Obtains a uniform root separation constant for monic polynomials from discriminant bounds,
taking the maximum with zero to secure nonnegativity.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

theorem monic_separation_reduction : MonicSeparationReduction := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm hdeg hdisc α hα β hβ => ?_⟩
  have h1 := (hB f hdeg hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have hOneLeRad : 1 ≤ radical3 f.discr := (hS.1 f.discr).1
  have hRadiusBound9 : radical3 f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have hNatAbsLe : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have hExp : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have computable_bound_principle : radical3 f.discr ≤ reducedDiscriminantSize f := by
    unfold reducedDiscriminantSize
    apply le_min hRadiusBound9
    have := Real.one_le_rpow hNatAbsLe hExp
    nlinarith
  have hdb : 0 < reducedDiscriminantSize f := lt_of_lt_of_le (by linarith) computable_bound_principle
  calc ‖α - β‖ ≤ B * reducedDiscriminantSize f * radical3 f.discr ^ ε := h1
    _ ≤ max B 0 * reducedDiscriminantSize f * radical3 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * reducedDiscriminantSize f * reducedDiscriminantSize f ^ ε := by
        gcongr
    _ = max B 0 * reducedDiscriminantSize f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end ArithmeticCore.MilnorWood2.ArithmeticModel
