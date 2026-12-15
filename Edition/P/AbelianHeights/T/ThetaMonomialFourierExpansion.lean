/- Reading edition
Shows each monomial in theta coordinates has an absolutely summable Fourier expansion over
rational matrix and vector indices, and extends this to expansions of arbitrary
polynomials.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem summable_hasSum_monomial_eval (hM : 0 < M) (hSummable16 : monomial_hasSum_expansion g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : sourceSiegel τ) :
    Summable (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖monomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z‖) ∧
      HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          monomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z)
        (eval (thetaEvalVector M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := hSummable16 hM m τ z hτ
  set f : (MonomialSlot m → Fin g → ℤ) → ℂ := fun n =>
    characteristicPhase3 n * expCharacter (quadraticExponent n) (linearExponent n) τ z with hf
  let F : (MonomialSlot m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (quadraticExponent n, linearExponent n)
  have key : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {shiftPair3}, f b =
        monomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z := by
    intro shiftPair3
    let e : F ⁻¹' {shiftPair3} ≃
        {n : MonomialSlot m → Fin g → ℤ //
          quadraticExponent n = shiftPair3.1 ∧ linearExponent n = shiftPair3.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [monomialFourierCoeff, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {shiftPair3}, f b
        = ∑' b : F ⁻¹' {shiftPair3}, characteristicPhase3 (e b).1 * expCharacter shiftPair3.1 shiftPair3.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = shiftPair3 := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show quadraticExponent b.1 = shiftPair3.1 from congrArg Prod.fst hb,
            show linearExponent b.1 = shiftPair3.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => characteristicPhase3 n.1 * expCharacter shiftPair3.1 shiftPair3.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun shiftPair3 => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem eval_eq_sum_coeff_mul_eval_monomial {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem fourier_expansion_of_eval : poly_expansion_of_monomial := by
  intro g M hFinite20 hSummable16 hM P τ z hτ
  have hmono := fun m => summable_hasSum_monomial_eval hM hSummable16 m τ z hτ
  have hForallPair : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      polyFourierCoeff P shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (monomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z) := by
    intro shiftPair3
    simp only [polyFourierCoeff, Finset.sum_mul, mul_assoc]
  simp only [hForallPair]
  rw [eval_eq_sum_coeff_mul_eval_monomial]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun shiftPair3 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end ArithmeticCore.AbelianHeights2
