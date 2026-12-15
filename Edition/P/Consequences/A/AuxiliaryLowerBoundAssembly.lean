/- Reading edition
Combines polynomial encodings, degree and length bounds, field membership and a
logarithmic budget inequality to prove the auxiliary lower bound on directional
derivatives of the torsion product.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open StatementData Real Module MvPolynomial

namespace LowerBoundAssemblyStep

private theorem sum_abs_coeff_eq_length {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (coeffNatAbsSum P : ℝ) := by
  simp [coeffNatAbsSum, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem log_nat_cast_le {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem torsionValueEval_cases {p : ℕ} (Λ : PeriodPair) (i : TorsionValueIndex p) :
    torsionValueEval Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      torsionValueEval Λ i = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∨
        torsionValueEval Λ i = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end LowerBoundAssemblyStep

open LowerBoundAssemblyStep in
theorem lower_bound_assembly_holds : LowerBoundAssemblyStep := by
  intro hSizeG hReductionEst hESpec hSize hGammaExists hSumMul p _ L _ j Λ A N T S b a k hp hReductionBound hGalois hN hT hS hb ha hk
  choose Q hQ using hSizeG
  have hE := hESpec p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := hGammaExists p L j Λ A Q N S b a k hGalois hS
  rw [hE, ← hγ]
  by_cases hGammaZero8 : γ = 0
  · left
    simp [hGammaZero8]
  right
  set l := torsionHeightBound (finrank ℚ L) (ht j) p with hl
  have hRed := (hReductionEst p L j Λ A l hp hReductionBound hGalois rfl).2.2 (TorsionValueIndex p) (derivativePolynomial Q S b a k)
    (torsionValueEval Λ) γ (torsionValueEval_cases Λ) hγ hGammaZero8
  obtain ⟨hSizeBound, hlen⟩ := hSize p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have hTOne : 1 ≤ T := by omega
  have hHtNonneg : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := hSumMul (finrank ℚ L) p T (ht j) (by omega) hTOne hT hHtNonneg
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlNonneg : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, torsionHeightBound]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have hTOneReal : (1 : ℝ) ≤ T := by exact_mod_cast hTOne
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have hLogSum : Real.log (∑ m ∈ (derivativePolynomial Q S b a k).support,
      |((derivativePolynomial Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [sum_abs_coeff_eq_length]
    exact log_nat_cast_le hB (by exact_mod_cast hlen)
  have hDegLe : ((derivativePolynomial Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast hSizeBound
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (derivativePolynomial Q S b a k).support,
      |((derivativePolynomial Q S b a k).coeff m : ℝ)|) + l / 10 * (derivativePolynomial Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hLogSum (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left hDegLe (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : AlgebraicNumbers2) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast hGammaZero8
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : AlgebraicNumbers2) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : AlgebraicNumbers2) : ℂ)‖ := Real.exp_log hpos

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
