/- Reading edition
Establishes simultaneous fourth and sixth power scaling of complex invariants and descends
the absence of complex multiplication along a number field extension with matching
j-invariants.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.C.ComplexEmbeddingsAreConjugate
import P.Consequences.P.PeriodLatticeRescalingLaws

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma exists_common_invariant_scaling {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have hcSixNe2 : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have heFourNe : e₄ = 0 := by  simpa [h4, hcSixNe2] using hK
    have heSixNe : e₆ ≠ 0 := by  rintro rfl; simp [heFourNe] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact hcSixNe2 (by simpa [heSixNe] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, heFourNe], ?_⟩
    rw [hμ]; field_simp
  by_cases hcSixNe2 : c₆ = 0
  · have heSixNe : e₆ = 0 := by simpa [h4, hcSixNe2] using hK.symm
    have heFourNe : e₄ ≠ 0 := by rintro rfl; simp [heSixNe] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [heFourNe] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [hcSixNe2, heSixNe]⟩
    rw [hμ]; field_simp
  have heFourNe : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [hcSixNe2] using hK.symm
    have heSixNe : e₆ = 0 := by simpa [h4] using this
    simp [heSixNe] at he
  have heSixNe : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [heFourNe, hcSixNe2] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have hNuNeZero : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero hcSixNe2 heFourNe) (mul_ne_zero heSixNe h4) (by simpa using hν.symm)
  refine ⟨ν, hNuNeZero, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem no_complex_multiplication_of_j_eq {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv2 V) = jInv2 W) (h : NoComplexMultiplication W) : NoComplexMultiplication V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := complex_embeddings_conjugate (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with hTauDef2
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have hSigmaDelta : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have hDeltaMap : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have hJEq : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [jInv2, map_div₀, map_pow, hτ] at this
    exact this.symm
  have hSigmaRel := congrArg σ V.c_relation
  have hTauRel := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hSigmaRel hTauRel
  have hSigmaNeq : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply hSigmaDelta; linear_combination hSigmaRel / 1728 + h0 / 1728
  have hTauNeq : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply hDeltaMap; linear_combination hTauRel / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff hDeltaMap hSigmaDelta] at hJEq
    linear_combination 1728 * hJEq - τ W.c₄ ^ 3 * hSigmaRel + σ V.c₄ ^ 3 * hTauRel
  obtain ⟨μ, hμ0, h4, hcSixNe2⟩ := exists_common_invariant_scaling hTauNeq hSigmaNeq hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_rescaled_period_pair L hμ0
  have hPL : IsCompatiblePeriodPair (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, hcSixNe2]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end ArithmeticResults.DegreeTheory
