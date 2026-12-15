/- Reading edition
Defines explicit constants and named statements for inverse Gamma growth, cusp form decay,
L-function growth, near-one bounds, derivative bounds at s = 1, small primes and period
bounds, plus computability.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def gammaInvConst : ℕ := 35

def cuspDecayConst (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def lFunctionGrowthConst (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def lFunctionGrowthValue : ℕ := lFunctionGrowthConst gammaInvConst (cuspDecayConst explicitPeterssonConstant)

noncomputable def nearOneRadius (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def nearOneConst (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def nearOneLevelConst (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def derivativeConst (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def derivativeConstValue : ℕ → ℕ → ℕ :=
  derivativeConst lFunctionGrowthValue nearOneConst (nearOneLevelConst doubleSuccPowTwoPowSucc)

def smallPrimeConst : ℕ := 2 ^ 26

def periodDerivativeConst (r n : ℕ) : ℕ := 3 * derivativeConstValue r n

def InvGammaGrowth (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def CuspFormDecay (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def LFunctionGrowth (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def NearOneBound (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ nearOneRadius A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def NearOneLevelBound (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → IsFrickeEigenform f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def DerivativeAtOneBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    hasIntegralQCoefficients f a → a 1 = 1 → satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → AdmissibleLFunctionExponent f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def SmallPrimeNonDivisor (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def PeriodDerivativeBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ → ∀ Ω : ℝ,
      (Ω = realPeriod (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def InvGammaGrowthStatement : Prop := InvGammaGrowth gammaInvConst

def CuspDecayStatement : Prop :=
  ∀ P : ℕ → ℕ, StripParsevalFormula → CuspFormNormCosetDecompositionAndBound → SlashIntegralChangeOfVariables → PeterssonBoundWithConstant P →
    CuspFormDecay (cuspDecayConst P)

def LFunctionGrowthStatement : Prop :=
  ∀ g c : ℕ, CuspFormMellinContinuation → CuspFormDecay c → InvGammaGrowth g →
    LFunctionGrowth (lFunctionGrowthConst g c)

def NearOneBoundStatement : Prop := NearOneBound nearOneConst

def NearOneLevelStatement : Prop :=
  ∀ D : ℕ → ℕ, CuspFormMellinContinuation → DivisorCountBoundWithConstant D → InvGammaGrowth gammaInvConst →
    NearOneLevelBound (nearOneLevelConst D)

def DerivativeBoundStatement : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), LFunctionGrowth A → NearOneBound L →
    NearOneLevelBound V → DerivativeAtOneBound (derivativeConst A L V)

def SmallPrimeStatement : Prop := SmallPrimeNonDivisor smallPrimeConst

def PeriodDerivativeStatement : Prop :=
  ∀ C : ℕ → ℕ → ℕ, WeierstrassLFunction → WeierstrassCoefficientBound → DerivativeAtOneBound C → RealPeriodLowerBound →
    LatticePeriodLowerBound → PeriodDerivativeBound (fun r n => 3 * C r n)

def ConstantsComputable3 : Prop :=
  Computable₂ nearOneConst ∧ Computable₂ derivativeConstValue ∧ Computable₂ periodDerivativeConst

end ArithmeticResults
