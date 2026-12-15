/- Reading edition
Defines explicit bounds for modular parametrizations, L-function derivatives, elliptic
curve heights and torsion representations, including conditional estimates with controlled
exceptional polynomials.
-/

module
public import P.Consequences.S.SignedFrickeModularityAndPeriodBounds
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements
public import P.Consequences.E.EllipticGaloisImageBoundStatements
public import P.Consequences.Q.QuarticReductionsForCubicPointBounds

@[expose] public section

namespace ArithmeticResults

open StatementData ArithmeticCore.PreperiodicPoints Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def importedSizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def ModularTranslateCountBound : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → hasIntegralMeromorphicQExpansion w → (∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def PeriodMultiplierBound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → satisfiesWeierstrassRecurrence W a →
    hasIntegralQCoefficients f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ hasScaledLatticePeriods (Gamma0 M) a c L

def CuspFormSizeBound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a →
    peterssonNormSquared f ≤ 10 * M * (1 + log M) ^ 4

def ModularFibreDegreeBound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    isCompatibleModularCurveData W L f → ∃ c D : ℕ, 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def AbcToInvariantBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    ImportedIsGloballyMinimal W →
      invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ importedSizeRoot ε K (curveWeightedRadical W)

def AbcModularParametrizationBound : Prop :=
  LevelBoundedSignedFrickeModularity → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), isCompatibleModularCurveData W L f ∧
        M ∣ 1728 * curveWeightedRadical W ∧ 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * curveWeightedRadical W * (9 + log (curveWeightedRadical W)) ^ 6 *
          importedSizeRoot ε K (curveWeightedRadical W) ^ 2

def FrickeCentralDerivativeBound : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → IsFrickeEigenform f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def LFunctionStripGrowthBound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def zeroFreeDerivativeConstant (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def ZeroFreeCentralDerivativeBound : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ zeroFreeDerivativeConstant r n * exp (m / (n + 1))

def CentralDerivativeBoundChoice {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (IsFrickeEigenform f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = zeroFreeDerivativeConstant r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def ConditionalGeneratorHeightBound : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → 0 < c →
    (∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P →
      c * shortCurveHeight A B ≤ canonicalHeight4 P) →
    (∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ s : Finset (ShortCurvePoint A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), isCompatibleModularCurveData W L f → IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G →
      CentralDerivativeBoundChoice f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * importedSizeRoot ε K (curveWeightedRadical W) *
            realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            canonicalHeight5 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * heightPairingDet2 (W.baseChange ℚ) P

def CentralValueNumeratorBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      isCompatibleModularCurveData W L f → IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → CentralDerivativeBoundChoice f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * importedSizeRoot ε K (curveWeightedRadical W)

def SmallImageJHeightEstimate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ GaloisImageContainsSL W p → logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + 40

def SmallImageHeightAndLargeImageBounds : Prop :=
  (∀ (d : ℕ) (A : ℝ), FieldInequalityAt d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ GaloisImageContainsSL W p →
      ht (jInv2 W) ≤ 100 * logConductorTwoSupport W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → AbcInequalityAt (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ curveWeightedRadical W → p.Prime → 13 ≤ p →
      GaloisImageContainsSL (W.baseChange ℚ) p

def FivePairExceptionalHeightBound (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ IsNonzeroMultihomogeneous G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, PairwiseProjectivelyDistinct x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (inverseCyclicBracketProduct x) ≤ crossRatioRadical x + ε * crossRatioHeightSum x + log |(discr F : ℝ)| + C

def FivePairToWeightedCubicHeightBound : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, FivePairExceptionalHeightBound d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end ArithmeticResults
