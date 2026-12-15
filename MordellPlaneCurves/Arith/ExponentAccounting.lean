import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ExplicitCutoffs
import MordellPlaneCurves.Arith.IntegralClearing
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.TowerComputability
import MordellPlaneCurves.Arith.WittModelSpecs
import MordellPlaneCurves.Arith.WronskianBounds
import RationalAbc.UniformTransfer

/-!
# Exponent Accounting and Integral Witness Reduction Bounds

Reading edition of project 11 `P.M10611` Layer 5 exponent-accounting modules:
- `P.M87940` (lines 1–74): explicit multiplier `explicitClearingMultiplier` (`w183009`),
  number-field bridge cutoff `cutoffNfBridge` (`w210927`), and specifications
  `IntegralReductionBoundProp` (`w244772`), `CutoffNfBridgeBoundsProp` (`w771819`), and
  `ClearingMultiplierBoundProp` (`w580355`).
- `P.M08460` (lines 1–163): unconditional polynomial bound `clearingMultiplierBound_holds`
  (`w302783` : `ClearingMultiplierBoundProp`), proving
  `explicitClearingMultiplier a N d ≤ (15 * a * N * d) ^ 40`.
- `P.M60108` (lines 1–86): unconditional polynomial bounds `cutoffNfBridgeBounds_holds`
  (`w336478` : `CutoffNfBridgeBoundsProp`), bounding `cutoffNfBridge a N d` by
  `(15 * a * N * d) ^ 36` and `extendedSize (cutoffNfBridge a N d)` by `(15 * a * N * d) ^ 288`.
- `P.M72736` (lines 1–54) & `P.M21353` (lines 101–285): pure arithmetic scaling lemmas
  (`combinedModelHeightFactor_bounds` / `w807799`, `integralReductionScaling` / `w280588`)
  and `integralReductionBound_of_witnessReduction` (`w249427` : `IntegralReductionBoundProp
  explicitClearingMultiplier`) and `numberFieldModelReduction_of_witnessReduction` (`w772490`), both
  conditional on the witness-dichotomy and prime-avoidance bundle `NumberFieldWitnessReductionProp`.

The multiplier in the integral model reduction (`P.M21353` / `P.M17409` / `P.M38393` / `P.M42691` / `P.M53745`):
`clearingHeightMultiplier` (`w562881`) is defined identically to `P.M21353` line 245:
```
clearingHeightMultiplier cClear a N d =
  (c₁ a N d + 1) * (c₂ a N d + c₃ a N d + 1) * (4 * wittWeightedThreshold a N + 4)
```
where `c₁ = witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor) cClear`,
`c₂ = charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor) charPIrredAvoidanceConst`,
and `c₃ = fiveVarNormAvoidanceConst resultantHouseFactor`. The last two terms control
the primes excluded by reduction of the model and by the five-variable witness.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial
open RationalAbcReading (integerLogHeight)
open RationalAbcReading.Certificates (PrimeFieldClosure)
open RationalAbcReading.UniformTransfer (extendedSize)

/-! ### Explicit Height Multipliers and Cutoff Parameters (`P.M53745`..`P.M21353`, `P.M87940`) -/

section Parameters

-- Project 11 · P.M08460 · line 16 (and P.M35372 / P.M27105)
/-- Resultant coefficient house factor `2 * (N + 1) ^ 2 * (a * N + N + 1)`. (`w579948`) -/
def resultantHouseFactor (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

-- Project 11 · P.M53745 · lines 13–18
/-- Bound `d + N * (a * (N - 1))` on the shift parameter `j`. (`w943011`) -/
def shiftChoiceBound (a N d : ℕ) : ℕ :=
  d + N * (a * (N - 1))

/-- Height factor `(a * N + 2) * (shiftChoiceBound a N d + d + 2)` from bivariate shifting.
(`w639024`) -/
def shiftHeightFactor (a N d : ℕ) : ℕ :=
  (a * N + 2) * (shiftChoiceBound a N d + d + 2)

/-- Combined shift height multiplier `cr * (1 + N + shiftHeightFactor) + 1 + shiftChoiceBound +
shiftHeightFactor`. (`w998672`) -/
def modelHeightShiftMultiplier (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + shiftHeightFactor a N d) + 1 + shiftChoiceBound a N d +
    shiftHeightFactor a N d

-- Project 11 · P.M21353 · lines 13–14
/-- Combined model-shift and integral-clearing multiplier `cm + cClear * (cm + 1)`. (`w528330`) -/
def witnessClearingMultiplier (cm cClear : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + cClear a N d * (cm a N d + 1)

-- Project 11 · P.M42691 · lines 15–18
/-- Coefficient slack `N * (a * N - 1) + N * (a * (N - 1))` in the syzygy/Wronskian matrix.
(`w722248`) -/
def syzygyCoeffSlack (a N : ℕ) : ℕ :=
  N * (a * N - 1) + N * (a * (N - 1))

/-- Norm multiplier for preserving `FieldModelData` gcd bounds modulo `p`. (`w713290`) -/
def charPReductionAvoidanceConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * syzygyCoeffSlack a N + 2) *
    (cr a N d * (a * N + N + a + 6) + 2 * syzygyCoeffSlack a N + 3)

-- Project 11 · P.M08460 · line 86 (from P.M42691)
/-- Rank-preserving integer-norm scale factor `64 * (N + 1) ^ 6 * (a * N + 1) ^ 4`. (`w392837`) -/
def rankPreservingScaleFactor (a N : ℕ) : ℕ :=
  64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

-- Project 11 · P.M17409 · lines 13–17 & 104
/-- Norm multiplier for preserving irreducibility modulo `p`. (`w450743`) -/
def charPIrredAvoidanceConst (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + wronskianMatrixCols a N) *
      (rankPreservingScaleFactor a N + (3 * N + 1) * (3 * a * N + 1) +
        wronskianMatrixCols a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + syzygyMatrixCols a N) *
      (rankPreservingScaleFactor a N + (2 * N + 1) * (2 * a * N + 1) +
        syzygyMatrixCols a N + 3)

/-- Sum of characteristic-`p` reduction and irreducibility avoidance bounds. (`w639034`) -/
def charPModelAvoidanceConst (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cg a N d + ci a N d

-- Project 11 · P.M38393 · lines 11–12
/-- Norm multiplier for preserving five-variable evaluation and resultant nonvanishing modulo `p`.
(`w712640`) -/
def fiveVarNormAvoidanceConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

-- Project 11 · P.M21353 · lines 101–102 & 245–247
/-- Combined height multiplier `(c₁ + 1) * (c₂ + c₃ + 1) * (4 * wittWeightedThreshold a N + 4)`.
(`w316249`) -/
def combinedModelHeightFactor (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (c2 a N d + c3 a N d + 1) * (4 * wittWeightedThreshold a N + 4)

/-- Full integral-witness height multiplier parameterized by the integral-clearing constant
`cClear`. (`w562881`) -/
def clearingHeightMultiplier (cClear : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combinedModelHeightFactor
    (witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor) cClear)
    (charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
      charPIrredAvoidanceConst)
    (fiveVarNormAvoidanceConst resultantHouseFactor)

-- Project 11 · P.M87940 · lines 12–14
/-- Explicit integral-witness height multiplier `clearingHeightMultiplier integralClearingConst`.
(`w183009`) -/
def explicitClearingMultiplier : ℕ → ℕ → ℕ → ℕ :=
  clearingHeightMultiplier integralClearingConst

/-- Number-field prime-selection bridge cutoff evaluated at `wittPrimeCutoff a N d`.
(`w210927`) -/
def cutoffNfBridge (a N d : ℕ) : ℕ :=
  nfBridgeCutoff (wittPrimeCutoff a N d)

end Parameters

/-! ### Target Specifications (`P.M87940`) -/

section Specs

-- Project 11 · P.M87940 · lines 27–61
/-- Separated-`(J₀, Q)` integral-witness reduction bound: given `c * (Q + 1) * X < ht t` and
`J₀ ≤ ht t`, produces an integral witness `(J, G₀, m0, z, τ0, M)` meeting all prime-selection and
characteristic-`p` model hypotheses. (`w244772`) -/
def IntegralReductionBoundProp (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * modelHeightParam G α β lam < absoluteLogHeight t →
    (J₀ : ℝ) ≤ absoluteLogHeight t →
    ∃ (J : ℝ) (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F)
      (τ0 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ τ0 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ0 * fiveVarWeight a l * J ∧
        τ0 * fiveVarWeight a l ≤ 1 / 5) ∧
      (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * wittWeightedThreshold a N * τ0 : ℝ) + 1 / wittPrimeCutoff a N d ≤
          (wittWeightedThreshold a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ wittPrimeCutoff a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
          wittPrimeCutoff a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (lam' : BivariatePoly (PrimeFieldClosure p)),
          IsCommRingBivariateForm a N (G₀.map (MvPolynomial.map σ)) ∧
          FieldModelData a N (reduceIntegralFormModP σ G₀) α' β' lam' ∧
          MvPolynomial.eval ![0, 1] (resultantNorm (reduceIntegralFormModP σ G₀)
            (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (resultantNorm (reduceIntegralFormModP σ G₀)
              (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (fiveVarRelation (G₀.map (MvPolynomial.map σ)) (σ m0) q) = 0

-- Project 11 · P.M87940 · lines 66–71
/-- Bounds `cutoffNfBridge a N d ≤ (15 * a * N * d) ^ 36`, `48 * d + 56 ≤ extendedSize (cutoffNfBridge a N d)`
and `2 * extendedSize (cutoffNfBridge a N d) + 2 ≤ (15 * a * N * d) ^ 288`. (`w771819`) -/
def CutoffNfBridgeBoundsProp : Prop :=
  ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
    cutoffNfBridge a N d ≤ (15 * a * N * d) ^ 36 ∧
      48 * d + 56 ≤ extendedSize (cutoffNfBridge a N d) ∧
      2 * extendedSize (cutoffNfBridge a N d) + 2 ≤ (15 * a * N * d) ^ 288

/-- Polynomial bound `explicitClearingMultiplier a N d ≤ (15 * a * N * d) ^ 40`. (`w580355`) -/
def ClearingMultiplierBoundProp : Prop :=
  ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
    explicitClearingMultiplier a N d ≤ (15 * a * N * d) ^ 40

end Specs

/-! ### Explicit Bound on `explicitClearingMultiplier` (`P.M08460`) -/

section ClearingMultiplierBounds

-- Project 11 · P.M08460 · lines 7–148
private theorem explicitClearingMultiplier_le_aux {a N d u : ℕ} (ha : a ≤ u) (hN : N ≤ u)
    (hd : d ≤ u) (hu : 1 ≤ u) :
    explicitClearingMultiplier a N d ≤ 15 ^ 40 * u ^ 40 := by
  have hPow : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => Nat.pow_le_pow_right (by omega) h
  have hOne : ∀ k : ℕ, 1 ≤ u ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hSelf : ∀ k : ℕ, k ≠ 0 → u ≤ u ^ k := fun k hk => Nat.le_self_pow hk u
  have hAN : a * N ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hN
  have hu2 : u ≤ u ^ 2 := hSelf 2 (by norm_num)
  have hR : resultantHouseFactor a N d ≤ 24 * u ^ 4 :=
    calc resultantHouseFactor a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * u) ^ 2 * (3 * u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (by linarith [hOne 2])
      _ = 24 * u ^ 4 := by ring
  have hQ : N * (a * (N - 1)) ≤ u ^ 3 :=
    calc N * (a * (N - 1)) ≤ u * (u * u) := Nat.mul_le_mul hN (Nat.mul_le_mul ha (by omega))
      _ = u ^ 3 := by ring
  have hChoice : shiftChoiceBound a N d ≤ 2 * u ^ 3 :=
    calc shiftChoiceBound a N d = d + N * (a * (N - 1)) := rfl
      _ ≤ 2 * u ^ 3 := by linarith [hSelf 3 (by norm_num)]
  have hShift : shiftHeightFactor a N d ≤ 15 * u ^ 5 :=
    calc shiftHeightFactor a N d = (a * N + 2) * (shiftChoiceBound a N d + d + 2) := rfl
      _ ≤ (3 * u ^ 2) * (5 * u ^ 3) :=
        Nat.mul_le_mul (by linarith [hOne 2]) (by linarith [hSelf 3 (by norm_num), hOne 3])
      _ = 15 * u ^ 5 := by ring
  have hModelShift : modelHeightShiftMultiplier resultantHouseFactor a N d ≤ 426 * u ^ 9 :=
    calc modelHeightShiftMultiplier resultantHouseFactor a N d
        = resultantHouseFactor a N d * (1 + N + shiftHeightFactor a N d) + 1 +
            shiftChoiceBound a N d + shiftHeightFactor a N d := rfl
      _ ≤ 24 * u ^ 4 * (17 * u ^ 5) + u ^ 9 + 2 * u ^ 9 + 15 * u ^ 9 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul hR (by linarith [hOne 5, hSelf 5 (by norm_num)])) (hOne 9))
          (by linarith [hPow 3 9 (by norm_num)])) (by linarith [hPow 5 9 (by norm_num)])
      _ = 426 * u ^ 9 := by ring
  have hIP : integralClearingConst a N d ≤ 6400 * u ^ 6 :=
    calc integralClearingConst a N d = 100 * (a * N + d + 2) ^ 3 := rfl
      _ ≤ 100 * (4 * u ^ 2) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [hOne 2]) _)
      _ = 6400 * u ^ 6 := by ring
  have hWitness : witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
      integralClearingConst a N d ≤ 2733226 * u ^ 15 :=
    calc witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
          integralClearingConst a N d
        = modelHeightShiftMultiplier resultantHouseFactor a N d +
          integralClearingConst a N d *
            (modelHeightShiftMultiplier resultantHouseFactor a N d + 1) := rfl
      _ ≤ 426 * u ^ 15 + 6400 * u ^ 6 * (427 * u ^ 9) :=
        Nat.add_le_add (by linarith [hPow 9 15 (by norm_num)])
          (Nat.mul_le_mul hIP (by linarith [hOne 9]))
      _ = 2733226 * u ^ 15 := by ring
  have hSlack : syzygyCoeffSlack a N ≤ 2 * u ^ 3 :=
    calc syzygyCoeffSlack a N = N * (a * N - 1) + N * (a * (N - 1)) := rfl
      _ ≤ u * u ^ 2 + u ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hN (le_trans (Nat.sub_le _ _) hAN)) hQ
      _ = 2 * u ^ 3 := by ring
  have hRA : resultantHouseFactor a N d * (a * N + N + a + 6) ≤ 216 * u ^ 6 :=
    calc resultantHouseFactor a N d * (a * N + N + a + 6) ≤ 24 * u ^ 4 * (9 * u ^ 2) :=
        Nat.mul_le_mul hR (by linarith [hOne 2])
      _ = 216 * u ^ 6 := by ring
  have hCharPRed : charPReductionAvoidanceConst resultantHouseFactor a N d ≤ 1338 * u ^ 10 :=
    calc charPReductionAvoidanceConst resultantHouseFactor a N d
        = d * (2 * syzygyCoeffSlack a N + 2) *
          (resultantHouseFactor a N d * (a * N + N + a + 6) +
            2 * syzygyCoeffSlack a N + 3) := rfl
      _ ≤ u * (6 * u ^ 3) * (223 * u ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith [hOne 3]))
          (by linarith [hPow 3 6 (by norm_num), hOne 6])
      _ = 1338 * u ^ 10 := by ring
  have hWron : wronskianMatrixCols a N ≤ 11 * u ^ 3 :=
    calc wronskianMatrixCols a N = (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + (3 * u) * (3 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [hOne 2]))
          (Nat.mul_le_mul (by omega) (by linarith [hOne 2]))
      _ = 11 * u ^ 3 := by ring
  have hSC : syzygyMatrixCols a N ≤ 4 * u ^ 3 :=
    calc syzygyMatrixCols a N = (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + u * (2 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [hOne 2]))
          (Nat.mul_le_mul (by omega) (by linarith [hOne 2]))
      _ = 4 * u ^ 3 := by ring
  have hIS : rankPreservingScaleFactor a N ≤ 65536 * u ^ 14 :=
    calc rankPreservingScaleFactor a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * u) ^ 6 * (2 * u ^ 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by linarith [hOne 2]) _)
      _ = 65536 * u ^ 14 := by ring
  have hCol3 : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * u ^ 3 :=
    calc (3 * N + 1) * (3 * a * N + 1) ≤ (4 * u) * (4 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [hOne 2])
      _ = 16 * u ^ 3 := by ring
  have hCol2 : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * u ^ 3 :=
    calc (2 * N + 1) * (2 * a * N + 1) ≤ (3 * u) * (3 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [hOne 2])
      _ = 9 * u ^ 3 := by ring
  have hIrred : charPIrredAvoidanceConst a N d ≤ 2622458 * u ^ 18 :=
    calc charPIrredAvoidanceConst a N d
        = d * ((3 * N + 1) * (3 * a * N + 1) + wronskianMatrixCols a N) *
            (rankPreservingScaleFactor a N + (3 * N + 1) * (3 * a * N + 1) +
              wronskianMatrixCols a N + 3) +
          d * ((2 * N + 1) * (2 * a * N + 1) + syzygyMatrixCols a N) *
            (rankPreservingScaleFactor a N + (2 * N + 1) * (2 * a * N + 1) +
              syzygyMatrixCols a N + 3) := rfl
      _ ≤ u * (27 * u ^ 3) * (65566 * u ^ 14) + u * (13 * u ^ 3) * (65552 * u ^ 14) :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [hPow 3 14 (by norm_num), hOne 14]))
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [hPow 3 14 (by norm_num), hOne 14]))
      _ = 2622458 * u ^ 18 := by ring
  have hCharP : charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
      charPIrredAvoidanceConst a N d ≤ 2623796 * u ^ 18 :=
    calc charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
          charPIrredAvoidanceConst a N d
        = charPReductionAvoidanceConst resultantHouseFactor a N d +
          charPIrredAvoidanceConst a N d := rfl
      _ ≤ 2623796 * u ^ 18 := by linarith [hPow 10 18 (by norm_num)]
  have hRN1 : resultantHouseFactor a N d * (N + 1) ≤ 48 * u ^ 5 :=
    calc resultantHouseFactor a N d * (N + 1) ≤ 24 * u ^ 4 * (2 * u) :=
        Nat.mul_le_mul hR (by omega)
      _ = 48 * u ^ 5 := by ring
  have hFiveVar : fiveVarNormAvoidanceConst resultantHouseFactor a N d ≤ 101 * u ^ 6 :=
    calc fiveVarNormAvoidanceConst resultantHouseFactor a N d
        = d * (1 + 4 * (N * (a * (N - 1))) + 2 * (resultantHouseFactor a N d * (N + 1))) := rfl
      _ ≤ u * (101 * u ^ 5) :=
        Nat.mul_le_mul hd (by linarith [hPow 3 5 (by norm_num), hOne 5])
      _ = 101 * u ^ 6 := by ring
  have hThresh : wittWeightedThreshold a N ≤ 26 * u ^ 5 :=
    calc wittWeightedThreshold a N = 8 * a * N ^ 2 * (a * N + 2) + 2 * a * (N - 1) := rfl
      _ ≤ 8 * u * u ^ 2 * (3 * u ^ 2) + 2 * u * u :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hN _))
            (by linarith [hOne 2]))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega))
      _ ≤ 26 * u ^ 5 := by linarith [hPow 2 5 (by norm_num)]
  calc explicitClearingMultiplier a N d
      = (witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
          integralClearingConst a N d + 1) *
          (charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
            charPIrredAvoidanceConst a N d +
            fiveVarNormAvoidanceConst resultantHouseFactor a N d + 1) *
          (4 * wittWeightedThreshold a N + 4) := rfl
    _ ≤ 2733227 * u ^ 15 * (2623898 * u ^ 18) * (108 * u ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by linarith [hOne 15])
          (by linarith [hPow 6 18 (by norm_num), hOne 18]))
        (by linarith [hOne 5])
    _ = 2733227 * 2623898 * 108 * u ^ 38 := by ring
    _ ≤ 15 ^ 40 * u ^ 40 := Nat.mul_le_mul (by norm_num) (hPow 38 40 (by norm_num))

-- Project 11 · P.M08460 · lines 149–161
/-- Explicit bound `explicitClearingMultiplier a N d ≤ (15 * a * N * d) ^ 40`. (`w302783`) -/
theorem clearingMultiplierBound_holds : ClearingMultiplierBoundProp := by
  intro a N d ha hN hd
  have ha' : a ≤ a * N * d :=
    calc a = a * 1 * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_left a (by omega)) hd
  have hN' : N ≤ a * N * d :=
    calc N = 1 * N * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_right N ha) hd
  have hd' : d ≤ a * N * d :=
    calc d = 1 * 1 * d := by ring
      _ ≤ a * N * d := Nat.mul_le_mul_right d (Nat.mul_le_mul ha (by omega))
  calc explicitClearingMultiplier a N d ≤ 15 ^ 40 * (a * N * d) ^ 40 :=
        explicitClearingMultiplier_le_aux ha' hN' hd' (by omega)
    _ = (15 * a * N * d) ^ 40 := by ring

end ClearingMultiplierBounds

/-! ### Explicit Bounds on `cutoffNfBridge` (`P.M60108`) -/

section CutoffNfBridgeBounds

-- Project 11 · P.M60108 · lines 7–56
private theorem wittTotalWeightBound_le_pow {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    wittTotalWeightBound a N ≤ 110 * (a ^ 2 * N ^ 4) := by
  unfold wittTotalWeightBound wittWeightedThreshold wittAuxBoundBase
  have hs : 2 * a * (N - 1) ≤ 2 * a * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
  have hA : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have h1 : 2 * (a ^ 2 * N ^ 3) ≤ a ^ 2 * N ^ 4 :=
    calc 2 * (a ^ 2 * N ^ 3) ≤ N * (a ^ 2 * N ^ 3) := Nat.mul_le_mul_right _ hN
      _ = a ^ 2 * N ^ 4 := by ring
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have h2 : 4 * (a * N ^ 2) ≤ a ^ 2 * N ^ 4 :=
    calc 4 * (a * N ^ 2) ≤ N ^ 2 * (a ^ 2 * N ^ 2) := Nat.mul_le_mul hN2 (Nat.mul_le_mul_right _ hA)
      _ = a ^ 2 * N ^ 4 := by ring
  have h3 : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero N)
  have h4 : 1 ≤ a * N ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

private theorem wittPrimeCutoff_add_two_mul_le {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hd : 1 ≤ d) :
    100 * (wittPrimeCutoff a N d + 2) ≤ (15 * a * N * d) ^ 4 := by
  have hP := wittTotalWeightBound_le_pow ha hN
  unfold wittPrimeCutoff
  have e1 : 2 * (d + 1) * wittTotalWeightBound a N ≤ 4 * d * (110 * (a ^ 2 * N ^ 4)) :=
    Nat.mul_le_mul (by omega) hP
  have e2 : 1 ≤ d * (a ^ 2 * N ^ 4) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpow : d * (a ^ 2 * N ^ 4) ≤ d ^ 4 * (a ^ 4 * N ^ 4) :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by norm_num)))
  nlinarith

private theorem nfBridgeCutoff_le (k : ℕ) : nfBridgeCutoff k ≤ 5120 * (k + 2) ^ 9 := by
  unfold nfBridgeCutoff nfBridgeScaleBound nfBridgePolyBound nfBridgeBaseBound
  have h1 : (k + 1) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (k + 2) ^ 5 ≤ (k + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (k + 1) ^ 3 ≤ (k + 2) ^ 7 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3)
      ≤ 32 * (k + 2) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 7 +
          16 * (k + 2) ^ 7) := by
        gcongr
    _ = 5120 * (k + 2) ^ 9 := by ring

private theorem le_nfBridgeCutoff (k : ℕ) : 512 * (k + 1) ≤ nfBridgeCutoff k := by
  unfold nfBridgeCutoff nfBridgeScaleBound nfBridgePolyBound nfBridgeBaseBound
  have h1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h2 : 16 ≤ 128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3 := by
    have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc 512 * (k + 1) ≤ 32 * (k + 1) ^ 2 * 16 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h2

-- Project 11 · P.M60108 · lines 58–84
/-- Explicit bounds on `cutoffNfBridge a N d` and `extendedSize (cutoffNfBridge a N d)`.
(`w336478`) -/
theorem cutoffNfBridgeBounds_holds : CutoffNfBridgeBoundsProp := by
  intro a N d ha hN hd
  have hk := wittPrimeCutoff_add_two_mul_le ha hN hd
  have h5 := five_mul_le_wittPrimeCutoff a N d
  unfold cutoffNfBridge
  have hs := nfBridgeCutoff_le (wittPrimeCutoff a N d)
  have hl := le_nfBridgeCutoff (wittPrimeCutoff a N d)
  generalize nfBridgeCutoff (wittPrimeCutoff a N d) = s at hs hl ⊢
  generalize wittPrimeCutoff a N d = k at hk h5 hs hl
  generalize 15 * a * N * d = X at hk ⊢
  have hX : 10 * s ≤ X ^ 36 := by
    have e : (100 * (k + 2)) ^ 9 ≤ (X ^ 4) ^ 9 := Nat.pow_le_pow_left hk 9
    calc 10 * s ≤ 10 * (5120 * (k + 2) ^ 9) := Nat.mul_le_mul_left _ hs
      _ = 51200 * (k + 2) ^ 9 := by ring
      _ ≤ 100 ^ 9 * (k + 2) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (100 * (k + 2)) ^ 9 := by ring
      _ ≤ (X ^ 4) ^ 9 := e
      _ = X ^ 36 := by ring
  have hs1 : 1 ≤ s := by omega
  have hpow8 : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) s
  unfold extendedSize
  refine ⟨by omega, by omega, ?_⟩
  have e : (10 * s) ^ 8 ≤ (X ^ 36) ^ 8 := Nat.pow_le_pow_left hX 8
  calc 2 * (1000 * s ^ 8) + 2 ≤ 10 ^ 8 * s ^ 8 := by omega
    _ = (10 * s) ^ 8 := by ring
    _ ≤ (X ^ 36) ^ 8 := e
    _ = X ^ 288 := by ring

end CutoffNfBridgeBounds

/-! ### Number-Field Witness Reduction Interface and `P.M72736` -/

section IntegralReduction

-- Project 11 · P.M21353 · lines 22–59
/-- Integral-model dichotomy. With `X = modelHeightParam G α β lam`, it asserts `1 ≤ d`, `1 ≤ X`,
`1 + log |discr F| ≤ X`, and either `ht t ≤ c₁ * X` for `c₁ = witnessClearingMultiplier
(modelHeightShiftMultiplier resultantHouseFactor) integralClearingConst` or an integral model
`(G₀, α₁, β₁, lam₁, m0, z)` with bounded house and nonvanishing discriminant values. (`w297383`) -/
def IntegralWitnessDichotomyProp : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ modelHeightParam G α β lam ∧
    1 + Real.log |(discr F : ℝ)| ≤ modelHeightParam G α β lam ∧
    (absoluteLogHeight t ≤
      (witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
        integralClearingConst a N d : ℕ) * modelHeightParam G α β lam ∨
      ∃ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F)
        (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        IsCommRingBivariateForm a N G₀ ∧
        ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
          (lam₁.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam ∧
        (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam ∧
        (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
          (∀ m, Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤
            witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
              integralClearingConst a N d * modelHeightParam G α β lam) ∧
          MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          fiveVarWeight a l * (absoluteLogHeight t +
            witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
              integralClearingConst a N d * modelHeightParam G α β lam)) ∧
        (d : ℝ) * (absoluteLogHeight t -
          witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
            integralClearingConst a N d * modelHeightParam G α β lam) ≤
          integerLogHeight (Algebra.norm ℤ (z 0)) ∧
        integerLogHeight (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) * (absoluteLogHeight t +
            witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
              integralClearingConst a N d * modelHeightParam G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0)

-- Project 11 · P.M17409 · lines 106–122
/-- Characteristic-`p` model-data prime-avoidance bound for an integral form `G₀`.
(`w658254`) -/
def CharPModelReductionAvoidanceProp : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F))
    (Λ : ℝ), 0 ≤ Λ →
    IsCommRingBivariateForm a N G₀ →
    ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
      (lam₁.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧
      integerLogHeight E ≤
        charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
          charPIrredAvoidanceConst a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          wittPrimeCutoff a N d < p →
        FieldModelData a N (reduceIntegralFormModP σ G₀)
          (wittConstCoeff (σ α₁)) (wittConstCoeff (σ β₁))
          (lam₁.map (wittConstCoeff.comp σ))

-- Project 11 · P.M38393 · lines 106–132
/-- Five-variable relation and resultant nonvanishing prime-avoidance bound extending `E₃`.
(`w791861`) -/
def FiveVarNormAvoidanceProp : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ)
    (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    IsCommRingBivariateForm a N G₀ →
    (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L →
    Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (fiveVarRelation G₀ m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧
      integerLogHeight E ≤ integerLogHeight E₃ +
        fiveVarNormAvoidanceConst resultantHouseFactor a N d * (1 + Λ) +
        2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
        IsCommRingBivariateForm a N (G₀.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (resultantNorm (reduceIntegralFormModP σ G₀)
          (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
        MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
          (resultantNorm (reduceIntegralFormModP σ G₀)
            (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
        wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval
          (fun l => σ (z l)) (fiveVarRelation (G₀.map (MvPolynomial.map σ)) (σ m0) q) = 0

/-- Bundled witness-reduction and prime-avoidance assumptions supplied by `NumberFieldBridge`
(`P.M21353`, `P.M17409`, `P.M38393`). -/
structure NumberFieldWitnessReductionProp : Prop where
  dichotomy : IntegralWitnessDichotomyProp
  charPAvoidance : CharPModelReductionAvoidanceProp
  fiveVarAvoidance : FiveVarNormAvoidanceProp

-- Project 11 · P.M21353 · lines 104–131
/-- Componentwise lower bounds on `combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1)`.
(`w807799`) -/
theorem combinedModelHeightFactor_bounds (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    Q ≤ combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    (c2 a N d + c3 a N d) * (c1 a N d + 1) ≤
      combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    2 * (2 * wittWeightedThreshold a N + 1) * c1 a N d ≤
      combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) := by
  unfold combinedModelHeightFactor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (c2 a N d + c3 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (c2 a N d + c3 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * wittWeightedThreshold a N + 1) * c1 a N d
        ≤ (c1 a N d + 1) * 1 * (4 * wittWeightedThreshold a N + 4) * 1 := by nlinarith
      _ ≤ _ := by gcongr <;> omega

-- Project 11 · P.M21353 · lines 133–153
private theorem wittPrimeCutoff_lower_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * wittPrimeCutoff a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * wittPrimeCutoff a N d := by
  unfold wittPrimeCutoff wittTotalWeightBound
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hmax1 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ (by omega)

-- Project 11 · P.M21353 · lines 155–243
/-- Real-number scaling inequalities for `J = (10 * max a d) * h` and `τ0 = (h + c₁ * X) / J`.
(`w280588`) -/
theorem integralReductionScaling (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (c2 a N d : ℝ) * (1 + c1 a N d * X) + c3 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧
      (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * wittWeightedThreshold a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / wittPrimeCutoff a N d ≤
        (wittWeightedThreshold a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ wittPrimeCutoff a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hGt hlo hhi hlE
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := combinedModelHeightFactor_bounds c1 c2 c3 a N d J₀ Q
  obtain ⟨s1, s2⟩ := wittPrimeCutoff_lower_bounds ha hN hd
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ combinedModelHeightFactor c1 c2 c3 a N d * (J₀ + Q + 1) →
      (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hX0) hGt
  have e1 := below _ hb1
  have e2 := below _ hb2
  have e3 := below _ hb3
  have e4 := below _ hb4
  have e5 := below _ hb5
  have e6 := below _ hb6
  push_cast at e1 e2 e3 e4 e5 e6
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * wittPrimeCutoff a N d := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * wittPrimeCutoff a N d := by exact_mod_cast s2
  have had1 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have had2 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkpos : (0 : ℝ) < wittPrimeCutoff a N d := by
    have : 0 < wittPrimeCutoff a N d := by
      unfold wittPrimeCutoff wittTotalWeightBound; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (wittPrimeCutoff a N d : ℝ)
  set n : ℝ := (wittWeightedThreshold a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hcX0 : 0 ≤ c * X := mul_nonneg hc0 hX0
  have hh0 : 0 < h := by linarith
  have hmh0 : 0 < m * h := mul_pos (by linarith) hh0
  have h10h : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hmh0, ?_, by linarith, by linarith, div_nonneg (by linarith) hmh0.le,
    div_mul_cancel₀ _ hmh0.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ hmh0]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hmh0]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right had1 hh0.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right had2 hh0.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left e6.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have hk_le : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hkpos hmh0]
      linarith [mul_le_mul_of_nonneg_right key hkpos.le, mul_le_mul_of_nonneg_right r1 hh0.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((c2 a N d : ℝ) + c3 a N d) * (1 + c * X) ≤
        ((c2 a N d : ℝ) + c3 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 hh0.le]

-- Project 11 · P.M72736 · lines 8–52 & P.M21353 · lines 249–285
private theorem integralReductionWitness_core (hW : NumberFieldWitnessReductionProp)
    {a N d J₀ J₁ Q : ℕ} {F : Type} [Field F] [NumberField F] (hd : Module.finrank ℚ F = d)
    {G : (BivariatePoly F)[X]} {α β : F} {lam : BivariatePoly F} (hD : ModelData a N G α β lam)
    {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0)
    (hGt : ((explicitClearingMultiplier a N d * (J₁ + Q + 1) : ℕ) : ℝ) *
      modelHeightParam G α β lam < absoluteLogHeight t)
    (hJ₀ : (J₀ : ℝ) ≤ absoluteLogHeight t ∨ J₀ = J₁) :
    ∃ (J : ℝ) (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F)
      (τ0 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ τ0 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ0 * fiveVarWeight a l * J ∧
        τ0 * fiveVarWeight a l ≤ 1 / 5) ∧
      (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * wittWeightedThreshold a N * τ0 : ℝ) + 1 / wittPrimeCutoff a N d ≤
          (wittWeightedThreshold a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ wittPrimeCutoff a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
          wittPrimeCutoff a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (lam' : BivariatePoly (PrimeFieldClosure p)),
          IsCommRingBivariateForm a N (G₀.map (MvPolynomial.map σ)) ∧
          FieldModelData a N (reduceIntegralFormModP σ G₀) α' β' lam' ∧
          MvPolynomial.eval ![0, 1] (resultantNorm (reduceIntegralFormModP σ G₀)
            (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (resultantNorm (reduceIntegralFormModP σ G₀)
              (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (fiveVarRelation (G₀.map (MvPolynomial.map σ)) (σ m0) q) = 0 := by
  obtain ⟨hd1, hX1, hXD, hDich⟩ := hW.dichotomy a N d F hd G α β lam hD s t hst
  have hc1 := (combinedModelHeightFactor_bounds
    (witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
      integralClearingConst)
    (charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
      charPIrredAvoidanceConst)
    (fiveVarNormAvoidanceConst resultantHouseFactor) a N d J₁ Q).2.2.2.1
  have hcR : (witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
      integralClearingConst a N d : ℝ) * modelHeightParam G α β lam < absoluteLogHeight t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hGt
  rcases hDich with hsmall | ⟨G₀, α₁, β₁, lam₁, m0, z, hform₀, hD₀, hG₀, hα₁, hβ₁, hlam₁, hm₀,
      hrel, hz, hlo, hhi, hm0ne, hz0ne, hres01, hresz⟩
  · linarith
  obtain ⟨E₃, hE₃ne, hE₃ht, hcharP⟩ := hW.charPAvoidance a N d F hd G₀ α₁ β₁ lam₁ _
    (by positivity) hform₀ hD₀ hres01 hG₀ hα₁ hβ₁ hlam₁
  set c1 := witnessClearingMultiplier (modelHeightShiftMultiplier resultantHouseFactor)
    integralClearingConst
  have hΛ : 0 ≤ (c1 a N d : ℝ) * modelHeightParam G α β lam := by positivity
  have hz0 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam := by
    simpa [fiveVarWeight] using hz 0
  have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam := by
    simpa [fiveVarWeight] using hz 2
  obtain ⟨E, hEne, hE₃dvd, hEht, hfiveVar⟩ := hW.fiveVarAvoidance a N d F hd G₀ m0 z E₃ _ _ hΛ
    (by linarith) hE₃ne hform₀ hG₀ hm₀ hz0 hz2 hm0ne hz0ne hres01 hresz fun q => (hrel q).2.2
  obtain ⟨_, hJ₁J, hJQ, hQcX, hτ0, hτJ, hτ5, hτa, hnx, hγ, hEwt⟩ :=
    integralReductionScaling c1
      (charPModelAvoidanceConst (charPReductionAvoidanceConst resultantHouseFactor)
        charPIrredAvoidanceConst)
      (fiveVarNormAvoidanceConst resultantHouseFactor) a N d J₁ Q hD.a1 hD.N2 hd1 _ _ _
      (integerLogHeight E) hX1 hGt hlo hhi (by linarith)
  have hJ₀J : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * absoluteLogHeight t := by
    rcases hJ₀ with hJt | rfl
    · exact hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
        (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
    · exact hJ₁J
  generalize ((10 * max a d : ℕ) : ℝ) * absoluteLogHeight t = J at *
  generalize (absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam) / J = τ at *
  refine ⟨J, G₀, m0, z, τ, E, hJ₀J, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hJQ,
    hτ0, fun l => ⟨?_, ?_⟩, fun i => ⟨(hrel i).1, fun m => ?_, (hrel i).2.2⟩, hnx, hγ, hEne,
    hEwt, fun p _ σ hpE hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(fiveVarWeight a l)) * hτJ)
  · fin_cases l <;> simp [fiveVarWeight] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hrel i).2.1 m) (Nat.cast_nonneg Q)).trans hQcX
  · obtain ⟨hGσ, hres01σ, hreszσ, hz0σ, hm0σ, hrelσ⟩ := hfiveVar p σ hpE
    exact ⟨_, _, _, hGσ, hcharP p σ (fun h => hpE (h.trans hE₃dvd)) hkp, hres01σ, hreszσ, hz0σ,
      hm0σ, hrelσ⟩

/-- Separated-threshold integral witness reduction bound (`P.M72736`), proved from
`NumberFieldWitnessReductionProp`. (`w249427`) -/
theorem integralReductionBound_of_witnessReduction (hW : NumberFieldWitnessReductionProp) :
    IntegralReductionBoundProp explicitClearingMultiplier := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hGt hJt
  rw [← zero_add Q] at hGt
  exact integralReductionWitness_core hW hd hD hst hGt (Or.inl hJt)

/-- Standard `NumberFieldModelReductionProp explicitClearingMultiplier`, proved from
`NumberFieldWitnessReductionProp`. (`w772490`) -/
theorem numberFieldModelReduction_of_witnessReduction (hW : NumberFieldWitnessReductionProp) :
    NumberFieldModelReductionProp explicitClearingMultiplier := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hGt
  exact integralReductionWitness_core hW hd hD hst hGt (Or.inr rfl)

end IntegralReduction

end MordellPlaneCurvesReading.Arith
