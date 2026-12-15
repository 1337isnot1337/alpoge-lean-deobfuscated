/- Reading edition
Selects a maximizing evaluation determinant over a finite set and uses the inverse matrix
to normalize functions so all evaluations are bounded by one.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem det_normalization_step_holds : DetNormalizationStep := by
  intro E P _ _ v r a ⟨Q₁, hQ₁⟩
  have : Nonempty (Fin r → P) := ⟨Q₁⟩
  let f : (Fin r → P) → ℝ := fun Q => v (Matrix.of fun i j => a i (Q j)).det
  obtain ⟨Q₀, hQ0Max⟩ := Finite.exists_max f
  let M : Matrix (Fin r) (Fin r) E := Matrix.of fun i j => a i (Q₀ j)
  have hpos : 0 < v M.det := lt_of_lt_of_le (v.pos hQ₁) (hQ0Max Q₁)
  have hDetNe : M.det ≠ 0 := v.pos_iff.mp hpos
  have hsup : (⨆ Q : Fin r → P, f Q) = v M.det :=
    le_antisymm (ciSup_le hQ0Max) (le_ciSup (Set.finite_range f).bddAbove Q₀)
  refine ⟨M⁻¹, ?_, ?_⟩
  · change v M⁻¹.det * (⨆ Q : Fin r → P, f Q) = 1
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hsup]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i y
    have key : ∑ j, M⁻¹ i j * a j y = (M⁻¹.mulVec fun j => a j y) i := rfl
    have hcol : M.updateCol i (fun j => a j y) =
        Matrix.of fun j k => a j (Function.update Q₀ i y k) := by
      ext j k
      by_cases h : k = i
      · subst h; simp
      · simp [h, M]
    rw [key, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, Matrix.cramer_apply, hcol, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
      map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hQ0Max (Function.update Q₀ i y)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
