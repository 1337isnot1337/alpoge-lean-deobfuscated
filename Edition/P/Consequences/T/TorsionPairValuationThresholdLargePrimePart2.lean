/- Reading edition
Combines Fricke, modular expansion, and ramification hypotheses to obtain a uniform
valuation threshold for two compatible torsion bases at primes p ≥ 1000.
-/

module
public import P.Consequences.F.FrickeApproximationAltExpansionPart2
public import P.Consequences.B.BalancedBinomialTruncationValuationsPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.J.JInvariantIntegralQExpansionPart3
public import P.Consequences.Q.QExpansionCoefficientIdentitiesPart3
public import P.Consequences.F.FrickeValuationMatrixRigidityPart2
public import P.Consequences.F.FrickeApproximationAtBoundedJPoles
public import P.Consequences.L.LargePrimeApproximationValuationBound

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma det_modular_reduction_eq_one2 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma inv_sign_smul_of_det_one {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have hEpsLe6 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEpsLe6, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_torsion_pair_threshold
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits)
    (hJsubO : jRamificationOrder) (hIndexJ : latticeJEqJ) (hSubset2 : puiseuxRootBound) (hQLower : QExpansionPolynomialInJ)
    (hQProp : SymmetricFunctionsPolynomialInJ) (hQBound : TwoVariableQExpansionPolynomialInJ)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hDisc : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : CompatibleTorsionBasis F L W₁ p ι ζ)
    (P₂ : CompatibleTorsionBasis F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (h₁ : 0 < -projectiveVanishingOrder v (jInv2 W₁) ∧ -projectiveVanishingOrder v (jInv2 W₁) < p)
    (h₂ : 0 < -projectiveVanishingOrder v (jInv2 W₂) ∧ -projectiveVanishingOrder v (jInv2 W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ))
    (κ : cyclotomicIntegers p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      FrickeValuationApprox P₁.e ν κ x₁ g₁ Λ' → FrickeValuationApprox P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          cyclotomicSquareTruncation ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := j_integral_expansion
  obtain ⟨hAOne5, hB₁⟩ := fricke_approx_matrix_eq_up_to_sign hWBound hHoms hΔ₁ hp P₁ hvSix h₁.1 ν hν
    κ ((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₁) : ℤ) / p)
  obtain ⟨hATwo2, hB₂⟩ := fricke_approx_matrix_eq_up_to_sign hWBound hHoms hDisc hp P₂ hvSix h₂.1 ν hν
    κ ((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₂) : ℤ) / p)
  obtain ⟨hJSource, hJt⟩ := exists_approx_valuation_bound hW8 hWBound hIndexJ hQBound hΔ₁ hDisc hp P₁ P₂ hR ψ hψ ρ hρ hwv
    hvSix h₁ h₂ ν hν κ hκ hc (max Λ (max hAOne5 hATwo2))
  obtain ⟨Λ₁, hJ₁⟩ := j_approx_of_fricke_approx hWBound hWAux4 hScale hIndexJ hΔ₁ hp P₁ hwv hvSix h₁ ν hν κ hc hJSource
  obtain ⟨Λ₂, hNonempty⟩ := j_approx_of_fricke_approx hWBound hWAux4 hScale hIndexJ hDisc hp P₂ hwv hvSix h₂ ν hν κ hc hJSource
  refine ⟨max (max Λ₁ Λ₂) (max hAOne5 hATwo2), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (hNonempty x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, det_modular_reduction_eq_one2,
      det_modular_reduction_eq_one2, Ring.inverse_one, hψ, one_mul, mul_one]
  have hMapEq2 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, inv_sign_smul_of_det_one (M := G₁) hε₁ (det_modular_reduction_eq_one2 g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D hDAux => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max hAOne5 hATwo2))) ?_⟩
  have hΛ := hD D hDAux
  rcases hMapEq2 with hMapEq2 | hMapEq2
  · rwa [hMapEq2] at hΛ
  · rw [hMapEq2] at hΛ
    simpa only [hR.coeff_sum_neg_matrix_eq hψ'] using hΛ

end ArithmeticResults
