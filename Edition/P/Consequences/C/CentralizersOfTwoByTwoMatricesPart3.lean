/- Reading edition
Shows that matrices commuting with a nonscalar two-by-two matrix lie in its span with the
identity and that an additional independent commutation condition forces scalarity.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart3

@[expose] public section

namespace ArithmeticResults

variable {p : ℕ} [Fact p.Prime]

private theorem eq_scalar_add_smul_iff_entries {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hZeroAux, hPair2, hAux2, hEleven⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hZeroAux, hPair2, hAux2, hEleven]
theorem eq_scalar_add_smul_of_commute {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have hTopLeft := e 0 0
  have hEntry01 := e 0 1
  have hEntry2 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hTopLeft hEntry01 hEntry2
  by_cases hPair2 : N 0 1 = 0
  · by_cases hAux2 : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          eq_scalar_add_smul_iff_entries.2 ⟨by ring, by simp [hPair2], by simp [hAux2], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have hPair01Eq : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -hEntry01 + (R 0 0 - R 1 1) * hPair2
      have hDerivedEq : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination hEntry2 - (R 1 1 - R 0 0) * hAux2
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), eq_scalar_add_smul_iff_entries.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [hPair2, mul_zero]
        exact (mul_eq_zero.mp hPair01Eq).resolve_right hd
      · rw [hAux2, mul_zero]
        exact (mul_eq_zero.mp hDerivedEq).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        eq_scalar_add_smul_iff_entries.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination hTopLeft
      · field_simp
        linear_combination hEntry2
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      eq_scalar_add_smul_iff_entries.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -hTopLeft
    · field_simp
      linear_combination -hEntry01

theorem scalar_of_commute_outside_span {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (hRatio : Commute R N) (hProduct5 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := eq_scalar_add_smul_of_commute hN hRatio
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have hbAux : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← hbAux, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := eq_scalar_add_smul_of_commute hR hProduct5.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end ArithmeticResults
