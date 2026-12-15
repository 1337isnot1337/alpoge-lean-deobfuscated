/- Reading edition
Given two CM-type integer matrices of determinant l conjugate mod p by ψ, constructs an
integer matrix relating their fixed points whose small multiples are all small witnesses
for ψ.
-/

module

public import P.AdditionalResults.P.ProportionalWitnessFromIntertwiner
public import P.AdditionalResults.T.TraceVanishingForTwistedIntertwiners
public import P.AdditionalResults.I.IntertwinerFromMatchingLowerRows
public import P.AdditionalResults.C.ConjugationReducesFixedPointMatrices
public import P.AdditionalResults.M.ModularActionCompatibility
public import P.AdditionalResults.W.WitnessMultiplesUnderSizeBounds
public import P.AdditionalResults.T.TwoByTwoConjugationIdentities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace ModularAction

private lemma intCast_ne_zero_of_lt {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma three_mul_le_of_factor_bounds {D x y L : ℤ} (hD : 0 < D) (hDFactor : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [hDFactor]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem exists_compatible_witness_multiples {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hLogHeight2 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : IsMobiusTransform A₁ τ₁ τ₁) (hτ₂ : IsMobiusTransform A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hPsi9 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → IsSmallModularWitness ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have hReal : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have hpGtFourth : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ hLogHeight2 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have hKindsBound : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have hpIntGtFourth : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast hpGtFourth
  have hLogBound4 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have hlEstimate : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have hSqLtThreeP : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (lower_left_ne_zero_and_disc_neg hs₁ hτ₁).2
  have hd₂ := (lower_left_ne_zero_and_disc_neg hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have hStepError : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hPsi9, e2] at e1
    have hCongr3 : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hCongr3
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, hCAux16⟩ := exists_conj_reduced_lower_left hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, hgTwoSpec⟩ := exists_conj_reduced_lower_left hs₂ hτ₂
  obtain ⟨B₁, hBOneDef⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, hBTwoDef⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, hSigmaOneApply⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, hPowerRelation⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← hBOneDef, ← hSigmaOneApply] at hB₁
  rw [← hBOneDef] at hc₁ hCAux16
  rw [← hBTwoDef, ← hPowerRelation] at hB₂
  rw [← hBTwoDef] at hc₂ hgTwoSpec
  rw [hA₁] at hCAux16
  rw [hA₂] at hgTwoSpec
  have hDetBOne : B₁.det = l := by
    rw [hBOneDef, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have hDetBTwo : B₂.det = l := by
    rw [hBTwoDef, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have hTraceBOne : B₁.trace = A₁.trace := by
    rw [hBOneDef, Matrix.trace_mul_cycle, coe_inv_mul_coe, Matrix.one_mul]
  have hTraceBTwo : B₂.trace = A₂.trace := by
    rw [hBTwoDef, Matrix.trace_mul_cycle, coe_inv_mul_coe, Matrix.one_mul]
  have hG₁ : IsMobiusTransform (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [hSigmaOneApply]
    exact affine_compatible_smul g₁ τ₁
  have hH₂ : IsMobiusTransform ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [hPowerRelation]
    have h := affine_compatible_smul g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have hExistsLift5 : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, IsMobiusTransform Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      conj_intertwiner_transfer g₁ g₂ (by rw [hBOneDef] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact IsMobiusTransform.mul hH₂ (IsMobiusTransform.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, IsMobiusTransform B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have hTraceEq7 : B₁.trace = B₂.trace := hTraceBOne.trans (hStepError.trans hTraceBTwo.symm)
  have hEvalAux23 : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := hTraceEq7
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have hDetEq : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := hDetBOne.trans hDetBTwo.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have hProdBound : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * hEvalAux23 - hDetEq
  rcases mul_eq_zero.mp hProdBound with h | h
  ·
    have hRealization : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', hYPrimeIntertwines, hYPrimeCompatible, hYPrimeBound4⟩ :=
      exists_intertwiner_of_lower_rows (hDetBOne.trans hDetBTwo.symm) hTraceEq7 hRealization hc₁
    obtain ⟨Y, hNonneg10, hValLe12, hDetAux7⟩ := hExistsLift5 (M := A₂) hYPrimeCompatible (by rw [← hBTwoDef]; exact hYPrimeIntertwines)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [hDetAux7]
      exact three_mul_le_of_factor_bounds hYPrimeCompatible.1 hYPrimeBound4 hCAux16 hgTwoSpec
    obtain ⟨X₀, hXZeroCompatible, ⟨c, -, hc⟩, hXZeroSpec3⟩ :=
      exists_witness_proportional_mod_p hp hSqLtThreeP hA₁ hd₁ hτ₁ hNonneg10 h3 hValLe12 hψ hPsi9
    exact ⟨X₀, hXZeroCompatible, fun k hkBound5 hk =>
      isWitness_smul_of_bounds hp hl hkBound5 (hKindsBound k hk) hXZeroCompatible.1 (Or.inr ⟨⟨c, hc⟩, hXZeroSpec3⟩)⟩
  ·
    have hRealization : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have hDetAdjugate : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, hDetBOne, hDetBTwo]
      norm_num
    have hTraceAdjugate : B₁.trace = B₂.adjugate.trace := by
      rw [hTraceEq7, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', hYPrimeIntertwines, hYPrimeCompatible, hYPrimeBound4⟩ := exists_intertwiner_of_lower_rows hDetAdjugate hTraceAdjugate hRealization hc₁
    obtain ⟨Y, hNonneg10, hValLe12, hDetAux7⟩ := hExistsLift5 (M := A₂.adjugate) hYPrimeCompatible
      (by rw [← adjugate_conj, ← hBTwoDef]; exact hYPrimeIntertwines)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [hDetAux7]
      refine three_mul_le_of_factor_bounds hYPrimeCompatible.1 hYPrimeBound4 hCAux16 ?_
      simpa [Matrix.adjugate_fin_two] using hgTwoSpec
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := intCast_ne_zero_of_lt (by norm_num) (by linarith)
      exact_mod_cast this
    have hMapIntertwines : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix hValLe12
      rw [map_mul, map_mul, RingHom.map_adjugate, adjugate_fin_two_eq_trace_sub] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [det_two_smul_sub_trace]
      have hDetMod : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have hTraceAux : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [hDetMod, hTraceAux, hA₂]
      have := intCast_ne_zero_of_lt (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have hPairing := Matrix.trace_mul_adjugate_eq_zero h2 hψ hPsi9 hMapIntertwines hB
    exact ⟨Y, hNonneg10, fun k hkBound5 hk =>
      isWitness_smul_of_bounds hp hl hkBound5 (hKindsBound k hk) hNonneg10.1 (Or.inl ⟨hPairing, h3⟩)⟩

end ModularAction
