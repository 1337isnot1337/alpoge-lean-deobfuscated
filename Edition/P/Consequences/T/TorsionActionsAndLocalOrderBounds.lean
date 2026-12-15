/- Reading edition
Shows that nonscalar inertia forces integral j to reduce to 0 or 1728 under the stated
hypotheses and derives a paired local order bound for p ≥ 1000.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.S.SmallDeterminantCompatibilityConditionsPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3
public import P.Consequences.S.ScalarInertiaAwayFromSpecialJValuesPart2
public import P.Consequences.E.ExceptionalJFrickeOrbitCongruences
public import P.Consequences.I.InertiaMatricesFromEllipticStabilizersPart2
public import P.Consequences.E.EllipticReferencePointStabilizerTracePart3
public import P.Consequences.E.EllipticCompatibleMatrixFamiliesPart2
public import P.Consequences.R.RamificationEstimatesForCompatibleMatricesPart2
public import P.Consequences.A.AlgebraicValuesAtCMPointsCopyPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma valuation_le_one_of_order_nonneg2 {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ projectiveVanishingOrder v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold projectiveVanishingOrder at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma trace_conjugate_mod_prime (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

private lemma nonscalar_of_conjugate_mod_nonscalar {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

private lemma j_special_mod_of_nonscalar_inertia
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeRel : frickeRelations) (hWpUnits : wpDifferenceUnits)
    (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits) (hIndexJ : latticeJEqJ)
    (hQExpPoly : QExpansionPolynomialInJ) (hSymmPoly : SymmetricFunctionsPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0)
    (hj : v.valuation F (jInv2 W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : IsInertiaAt2 w σ) (hM : RepresentsTorsionAction P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (jInv2 W - c) < 1 := by
  by_contra hNonzero
  push Not at hNonzero
  have h0 := hNonzero 0 (Or.inl rfl)
  have h1728 := hNonzero 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := inertia_scalar_of_j_units hFrickeInv hFrickeExp hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hIndexJ hQExpPoly hSymmPoly hΔ hp hζ
    P hwv hOrdZero3 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

private lemma exists_valued_field_for_special_j (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hIndexJ : latticeJEqJ)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), ValuationExtendsPrimeOrder ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → ContainsEllipticModularValues K p c := by
  obtain ⟨S₀, hSZero, hSZeroBound, hS0Spec⟩ :=
    cm_values_finite_algebraic hFrickeInv hFrickeExp hWpUnits hOrbitPoly hSymmPoly hIndexJ p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, hSOneBound, hSOneSpec⟩ :=
    cm_values_finite_algebraic hFrickeInv hFrickeExp hWpUnits hOrbitPoly hSymmPoly hIndexJ p (c := 1728) (Or.inr rfl)
  have hAlgebraic : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [hSZeroBound s hs, hSOneBound s hs]
  obtain ⟨K, hK, v', hSK, hExtends4⟩ := exists_subfield_extending_valuation ι w (S₀ ∪ S₁) (hSZero.union hS₁) hAlgebraic
  refine ⟨K, hK, v', hExtends4, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (hS0Spec γ k a b).1), hSK (Set.mem_union_left _ (hS0Spec γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (hSOneSpec γ k a b).1),
      hSK (Set.mem_union_right _ (hSOneSpec γ k a b).2)⟩

theorem largePrimeDetBound_of_intertwining
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFrickeRel : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hPuiseux : puiseuxRootBound) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    (hIntertwiner : intertwinerCompatibleMultiples) (hTwisted : twistedCommutatorCompatibleMultiples)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hDeltaTwoNe2 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : CompatibleTorsionBasis F L W₁ p ι ζ)
    (P₂ : CompatibleTorsionBasis F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (hRhoNonneg22 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0)
    (h₁ : 0 ≤ projectiveVanishingOrder v (jInv2 W₁)) (h₂ : 0 ≤ projectiveVanishingOrder v (jInv2 W₂))
    (hReduction65 : IsExceptionalJOrder v (jInv2 W₁) ∨ IsExceptionalJOrder v (jInv2 W₂))
    (hCompat93 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w σ ∧
      RepresentsTorsionAction P₁.e σ M₁ ∧ RepresentsTorsionAction P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      IntertwinesOrScalesTracelessPart ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      RepresentsTorsionAction P₁.e σ M₁ → RepresentsTorsionAction P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 W₁)) (algebraMap F L (jInv2 W₂)) w
      (relativeRamificationIndex (F := F) w * fourthRootThreshold p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := hCompat93
  have hv₁ := valuation_le_one_of_order_nonneg2 h₁
  have hv₂ := valuation_le_one_of_order_nonneg2 h₂
  have hDetNeZero : ψ.det ≠ 0 := hψ ▸ ht
  have hDetUnit : IsUnit ψ.det := isUnit_iff_ne_zero.2 hDetNeZero
  have hPsiUnit : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 hDetUnit
  have hNotScalar : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine hPsiUnit.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have hTraceEq : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hDetUnit, Matrix.one_mul]
    · rw [h]
  obtain ⟨c₁, hc₁, hC1Spec⟩ := j_special_mod_of_nonscalar_inertia hFrickeInv hFrickeExp hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hIndexJ hQExpPoly hSymmPoly hΔ₁ hp hζ
    P₁ hwv hOrdZero3 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, hC2Spec⟩ := j_special_mod_of_nonscalar_inertia hFrickeInv hFrickeExp hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hIndexJ hQExpPoly hSymmPoly hDeltaTwoNe2 hp hζ
    P₂ hwv hOrdZero3 hv₂ hσ hM₂ hNotScalar
  obtain ⟨K, hK, v', hExtends4, hWSpec⟩ :=
    exists_valued_field_for_special_j hFrickeInv hFrickeExp hWpUnits hOrbitPoly hSymmPoly hIndexJ ι w p
  obtain ⟨g₁, hm₁⟩ := exists_fricke_match_of_j_congruence hFrickeInv hFrickeExp hFrickeRel hWpUnits hOrbitPoly hJSurj hIndexJ hQExpPoly hSymmPoly hΔ₁ hp hζ P₁ hwv hOrdZero3
    hc₁ hC1Spec K hK v' hExtends4 (hWSpec c₁ hc₁)
  obtain ⟨g₂', hG2Spec⟩ := exists_fricke_match_of_j_congruence hFrickeInv hFrickeExp hFrickeRel hWpUnits hOrbitPoly hJSurj hIndexJ hQExpPoly hSymmPoly hDeltaTwoNe2 hp hζ P₂ hwv hOrdZero3
    hc₂ hC2Spec K hK v' hExtends4 (hWSpec c₂ hc₂)
  obtain ⟨U₁, hU₁, hU1Spec⟩ := inertia_matrix_eq_conj_stabilizer hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hRigidity5 hIndexJ hQExpPoly hSymmPoly
    hΔ₁ hp hζ P₁ hwv hOrdZero3 hv₁ hc₁ K hK v' hExtends4 (hWSpec c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨u2, hU2Mem, hU2Spec⟩ := inertia_matrix_eq_conj_stabilizer hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hRigidity5 hIndexJ hQExpPoly hSymmPoly
    hDeltaTwoNe2 hp hζ P₂ hwv hOrdZero3 hv₂ hc₂ K hK v' hExtends4 (hWSpec c₂ hc₂) hG2Spec hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((u2.1.trace : ℤ) : ZMod p) := by
      rw [← trace_conjugate_mod_prime g₁ U₁, ← trace_conjugate_mod_prime g₂' u2, ← hU1Spec, ← hU2Spec, hTraceEq]
    have t₁ := trace_of_elliptic_reference_stabilizer c₁ U₁ hU₁ (nonscalar_of_conjugate_mod_nonscalar (hU1Spec ▸ hns))
    have t₂ := trace_of_elliptic_reference_stabilizer c₂ u2 hU2Mem (nonscalar_of_conjugate_mod_nonscalar (hU2Spec ▸ hNotScalar))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c₁) P₂.τ (ellipticReferencePoint c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', hG2Spec, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, hU2Spec2⟩ := inertia_matrix_eq_conj_stabilizer hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hRigidity5 hIndexJ hQExpPoly hSymmPoly
    hDeltaTwoNe2 hp hζ P₂ hwv hOrdZero3 hv₂ hc₁ K hK v' hExtends4 (hWSpec c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := exists_elliptic_compatible_matrices hIntertwiner hTwisted hp c₁ hU₁ hU₂ hDetNeZero
    (by rw [← hU1Spec]; exact hns) (by rw [← hU1Spec, ← hU2Spec2]; exact hcomp)
    (by rw [← hU1Spec, ← hU2Spec2]; exact hg)
  have hAux := compatible_matrix_card_ramification hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hJRamification hIndexJ hPuiseux hQExpPoly hSymmPoly hTwoVarQExp
    hΔ₁ hDeltaTwoNe2 hp hζ P₁ P₂ hR ψ hψ ρ hρ hRhoNonneg22 hwv hOrdZero3 hc₁ hC1Spec hC2Spec K hK v' hExtends4 (hWSpec c₁ hc₁) hm₁ hm₂ s hs
  have hb : ∀ j : F, 0 ≤ projectiveVanishingOrder v j → min 0 (projectiveVanishingOrder w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [vanishing_order_algebraMap_eq_mul_ramification hwv]
    have : (0 : ℤ) ≤ relativeRamificationIndex (F := F) w * projectiveVanishingOrder v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold WeightedJOrderBound weightedNegativeJOrders fourthRootThreshold
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (relativeRamificationIndex (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * relativeRamificationIndex (F := F) w : ℝ) / 3 := by ring
  linarith

end ArithmeticResults
