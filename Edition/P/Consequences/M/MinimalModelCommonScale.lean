/- Reading edition
Uses a rational change to a short Weierstrass model and its discriminant formula to bound
the common fourth and sixth power scale of a minimal model by six.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma short_model_discriminant (a b : ℤ) :
    (⟨0, 0, 0, -27 * a, -54 * b⟩ : WeierstrassCurve ℤ).Δ = 1259712 * (a ^ 3 - b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private lemma exists_scaled_short_model_change (W : WeierstrassCurve ℤ) (u : ℕ) (hu : 0 < u)
    (a b : ℤ) (ha : W.c₄ = (u : ℤ) ^ 4 * a) (hb : W.c₆ = (u : ℤ) ^ 6 * b) :
    ∃ C : VariableChange ℚ,
      (⟨0, 0, 0, -27 * a, -54 * b⟩ : WeierstrassCurve ℤ).baseChange ℚ = C • W.baseChange ℚ := by
  have hUSixNe : (u : ℚ) / 6 ≠ 0 := by positivity
  have ha' := congrArg (Int.cast : ℤ → ℚ) ha
  have hb' := congrArg (Int.cast : ℤ → ℚ) hb
  simp only [c₄, c₆, b₂, b₄, b₆] at ha' hb'
  push_cast at ha' hb'
  have ha'' : (a : ℚ) = ((W.a₁ ^ 2 + 4 * W.a₂ : ℚ) ^ 2 - 24 * (2 * W.a₄ + W.a₁ * W.a₃)) /
      (u : ℚ) ^ 4 := by
    rw [eq_div_iff (by positivity)]; linear_combination -ha'
  have hBEq : (b : ℚ) = (-(W.a₁ ^ 2 + 4 * W.a₂ : ℚ) ^ 3 +
      36 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃) - 216 * (W.a₃ ^ 2 + 4 * W.a₆)) /
      (u : ℚ) ^ 6 := by
    rw [eq_div_iff (by positivity)]; linear_combination -hb'
  refine ⟨⟨Units.mk0 _ hUSixNe, -((W.a₁ : ℚ) ^ 2 + 4 * W.a₂) / 12, -(W.a₁ : ℚ) / 2,
    -((W.a₃ : ℚ) + (-((W.a₁ : ℚ) ^ 2 + 4 * W.a₂) / 12) * W.a₁) / 2⟩, ?_⟩
  ext <;> simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    Units.val_inv_eq_inv_val, Units.val_mk0, algebraMap_int_eq, eq_intCast] <;> push_cast
  · ring
  · ring
  · ring
  · rw [ha'']; field_simp; ring
  · rw [hBEq]; field_simp; ring

theorem minimal_model_common_scale_bound : MinimalModelCommonScaleBound := by
  rintro W hΔ hDisc u hu ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨C, hC⟩ := exists_scaled_short_model_change W u hu a b ha hb
  have hle := hDisc C _ hC
  rw [short_model_discriminant] at hle
  have hrel : 1728 * W.Δ = (u : ℤ) ^ 12 * (a ^ 3 - b ^ 2) := by
    rw [W.c_relation, ha, hb]; ring
  have key : (u : ℤ) ^ 12 * (1259712 * (a ^ 3 - b ^ 2)) = 6 ^ 12 * W.Δ := by
    linear_combination (-1259712) * hrel
  have h1 : (u : ℤ) ^ 12 * |W.Δ| ≤ 6 ^ 12 * |W.Δ| :=
    calc (u : ℤ) ^ 12 * |W.Δ| ≤ (u : ℤ) ^ 12 * |1259712 * (a ^ 3 - b ^ 2)| :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = |6 ^ 12 * W.Δ| := by
          rw [← key, abs_mul ((u : ℤ) ^ 12),
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ (u : ℤ) ^ 12)]
      _ = 6 ^ 12 * |W.Δ| := by rw [abs_mul]; norm_num
  have h2 : (u : ℤ) ^ 12 ≤ 6 ^ 12 := le_of_mul_le_mul_right h1 (abs_pos.mpr hΔ)
  have h3 : (u : ℤ) ≤ 6 :=
    (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h2
  exact_mod_cast h3

end ArithmeticResults
