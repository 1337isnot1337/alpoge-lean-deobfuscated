/- Reading edition
Uses that rational number fields have discriminant 1, height lower bounds for (u − 3)ⁿ + 1
and square denominators to derive a lower bound on the discriminant coefficient.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace DiscriminantCoefficientLowerBound

theorem discr_eq_one_of_finrank_one (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem log_abs_discr_nonneg49 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem logHeight_shift_pow_lower (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem isSquare_den_shift_pow (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end DiscriminantCoefficientLowerBound

theorem discriminant_coefficient_bound_holds : DiscriminantBoundReduction2 := by
  intro hb hAux2 g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := hAux2 n r α β B hn hF
  set β' := max β 0 with hβ'
  have hBetaLt : β' < 1 := max_lt hβ one_pos
  have hBetaNonneg : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have hTNonneg : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, huvProp, huv, hsq, hM⟩, -⟩ :=
    hb.rootExtension (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have hHeightGe : T + 1 ≤ logHeight₁ z := by
    have := DiscriminantCoefficientLowerBound.logHeight_shift_pow_lower u n hn
    linarith
  have hzNe : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at hHeightGe
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, hThetaInt, hThetaHeight⟩ := hb.initial4 z 2 two_pos
  have hThetaNeZero : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact hzNe (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (hThetaInt.trans hr) (by exact_mod_cast huvProp) hThetaNeZero
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [shiftedPowerAddOne, map_ofNat])
  have hd := DiscriminantCoefficientLowerBound.log_abs_discr_nonneg49 F
  have hLogHeightLe : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have hFinrankPos : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [DiscriminantCoefficientLowerBound.discr_eq_one_of_finrank_one F h1] at hLogHeightLe
    rw [h1] at hThetaHeight
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at hLogHeightLe
    push_cast at hThetaHeight
    nlinarith
  · have hq := hb.final2 F θ z hgen hθ (DiscriminantCoefficientLowerBound.isSquare_den_shift_pow u n hsq) h2
    rw [h2] at hThetaHeight
    push_cast at hThetaHeight
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq hBetaNonneg
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left hHeightGe (by linarith)
    nlinarith [abs_nonneg s]

end ArithmeticCore.MilnorWood2.Algebra3
