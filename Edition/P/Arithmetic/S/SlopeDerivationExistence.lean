/- Reading edition
Relates logarithmic dimension values to size of nonnegative reals, constructs a derivation
killing constants with derivative one at the transcendental, and proves normalized slope
derivations exist for every scaled point.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open IntermediateField
open scoped NNReal

namespace SlopeDerivationProof

theorem one_lt_of_dim_eq_neg_one {x : ℝ≥0} (h : size2 x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold size2 at h
  linarith

theorem lt_one_of_neg_log_eq_one {x : ℝ≥0} (h : size2 x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold size2 at h
  linarith

theorem neg_log_inv2 (x : ℝ≥0) : size2 x⁻¹ = -size2 x := by
  simp [size2, Real.log_inv]

theorem exists_derivation_t_eq_one (cl : FunctionFieldInputs) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : FunctionFieldBase L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.setupB L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.setupA L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem valuation_algebra_map_le_one12 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : NormalizedPlace L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end SlopeDerivationProof

open SlopeDerivationProof in
theorem slope_derivation_exists : ScaledLogDerivationOfInputs := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, hdProp, hdt⟩ := exists_derivation_t_eq_one cl ht
  refine ⟨d, hdProp, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := one_lt_of_dim_eq_neg_one hinf
    have htNeZero : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have hDerivSelf : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have hInvEqOne : size2 (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, neg_log_inv2, hinf]
      norm_num
    obtain ⟨hLogDeriv11, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [hdProp]⟩)
      (inv_ne_zero htNeZero) hbu (by rw [hDerivSelf])
    refine ⟨-t, hLogDeriv11, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [hdProp]) hDerivSelf c hc
      refine ⟨ρ, by rw [h1, hInvEqOne, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (valuation_algebra_map_le_one12 b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := lt_one_of_neg_log_eq_one hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, size2] at hc₀
    have hDerivSelf : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, hdProp, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨hLogDeriv11, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [hdProp]⟩) hu0 hbu (by rw [hDerivSelf])
    refine ⟨t - algebraMap L Ω c₀, hLogDeriv11, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [hdProp]) hDerivSelf c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (valuation_algebra_map_le_one12 b c₀)
      exact absurd (one_lt_of_dim_eq_neg_one hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have hSubNeZero : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ hSubNeZero]; exact hbu), b.2.1 _ hSubNeZero] at hc
        simp [size2] at hc

end ArithmeticCore.ValuedFunctionFields.Conjugation
