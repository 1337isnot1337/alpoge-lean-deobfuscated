import Mathlib.Computability.Partrec
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.Transfer
import MordellPlaneCurves.Reduction
import MordellPlaneCurves.Arith.CharPModelCore
import MordellPlaneCurves.Arith.CurveModelReductions
import MordellPlaneCurves.Arith.ExplicitCutoffs
import MordellPlaneCurves.Arith.ExponentAccounting
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.SinglePlaceAuxiliary
import MordellPlaneCurves.Arith.TowerComputability
import MordellPlaneCurves.Arith.WittEmbeddingBridge
import MordellPlaneCurves.Arith.WittModelSpecs
import RationalAbc.Cutoff
import RationalAbc.Growth
import RationalAbc.Height
import RationalAbc.PrimeSelection
import RationalAbc.UniformTransfer

/-!
# Final Arithmetic Assembly for Effective Mordell on Plane Curves

Reading edition of project 11 `P.M10611` top-level arithmetic assembly modules:
- `P.M81657` (lines 1–75): uniform homogeneous arithmetic height bounds
  (`uniformHomogeneousArithmeticHeightBound_of_selection_and_reduction` / `w155288`,
  `existsHomogeneousArithmeticHeightBound_of_selection_and_reduction` / `w305037`) using
  `WittEmbeddingBridge.uniformHomogeneousArithmeticHeightBound_of_primeSelection` (`w706350`)
  and `SinglePlaceAuxiliary.singlePlaceWittAuxiliary_of_depthTwoNonvanishing` (`w017148`).
- `P.M27943` (lines 1–114): `Computable` witnesses for `wittPrimeCutoff` (`w208095`),
  `wittArithmeticFactor` (`w939723`), `singleScaleCutoff` (`w144059`),
  `clearingHeightMultiplier` (`w689344`), and the uniform arithmetic factor
  (`computableHomogeneousArithmeticHeightBound_of_selection_and_reduction` / `w236926`).
- `P.M36610` (lines 1–88): normalized homogeneous arithmetic height-bound existence and
  computability adapters (`w085345`, `w902140`). This edition contains only the conditional
  `computablePairHomogeneousArithmeticHeightBound_of_selection_and_reduction` (`w902140`).
- `P.M10611` (lines 1–269): reuses `MordellPlaneCurves.Transfer` (`absoluteLogHeight_nonneg`,
  `log_abs_discr_nonneg`, `height_transfer_mul`, `height_transfer`), takes as hypotheses
  `SplitPreliminarySelectionProp` (`w377850`), `PointwiseTransfer` (`w126023`),
  `NumberFieldBridgeProp nfBridgeCutoff` (`w631426`), `IntegralReductionBoundProp` (`w249427`),
  and uses the `PowBound` exponent bounds (`powBound_splitCutoffs` / `w137123`) to prove:
  - `arithmetic_height_of_bridge_and_selection` (`w238596` : `ArithmeticHeightProp`),
  - `superellipticHeightBound_of_arithmetic` (`w604577` : `SuperellipticHeightBoundProp`),
  - `smoothPlaneHeightBound_of_arithmetic` (`w205797` : `SmoothPlaneHeightBoundProp`),
  and the corresponding bridge-and-selection corollaries.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial
open RationalAbcReading
open RationalAbcReading.UniformTransfer

/-! ### Uniform Homogeneous Bounds (`P.M81657`) -/

section UniformHomogeneous

-- Project 11 · P.M68965 · line 8
/-- Single-scale uniform prime-selection cutoff `2 ^ (k + 2) ^ 80`. (`w658245`) -/
def singleScaleCutoff (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

-- Project 11 · P.M81657 · lines 60–73
/-- Single-place char-`p` Witt auxiliary polynomial existence (`P.M65318` + `P.M26163`).
(`w017148`) -/
theorem singlePlaceWittAuxiliary_holds : SinglePlaceWittAuxiliaryProp :=
  singlePlaceWittAuxiliary_of_depthTwoNonvanishing depthTwoNonvanishing_holds

/-- Uniform arithmetic factor parameterized by the integral-clearing multiplier `cClear`.
(`w810912`) -/
def uniformArithmeticFactor (cClear : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  wittArithmeticFactor singleScaleCutoff nfBridgeCutoff (clearingHeightMultiplier cClear)

/-- Concrete uniform arithmetic factor using `integralClearingConst`. (`w161060`) -/
def explicitUniformArithmeticFactor : ℕ → ℕ → ℕ → ℕ :=
  uniformArithmeticFactor integralClearingConst

/-- Existence specification for a real homogeneous arithmetic height bound for each `(a, N, d)`.
(`w227225` / `w165611`) -/
def ExistsHomogeneousArithmeticHeightBoundProp : Prop :=
  ∀ a N d : ℕ, ∃ A : ℝ, HomogeneousArithmeticHeightBound a N d A

/-- Uniform homogeneous arithmetic height bound with factor `explicitUniformArithmeticFactor`,
given `SingleScaleUniformPrimeSelection`, `NumberFieldBridgeProp`, and
`NumberFieldModelReductionProp`. (`w155288`) -/
theorem uniformHomogeneousArithmeticHeightBound_of_selection_and_reduction
    (hB : SingleScaleUniformPrimeSelection singleScaleCutoff)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hNF : NumberFieldModelReductionProp explicitClearingMultiplier) :
    UniformHomogeneousArithmeticHeightBound explicitUniformArithmeticFactor :=
  uniformHomogeneousArithmeticHeightBound_of_primeSelection hB hBridge hNF
    singlePlaceWittAuxiliary_holds product_witt_auxiliary

/-- Variant deriving `NumberFieldModelReductionProp` from `NumberFieldWitnessReductionProp`. -/
theorem uniformHomogeneousArithmeticHeightBound_of_bridge_and_selection
    (hB : SingleScaleUniformPrimeSelection singleScaleCutoff)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hW : NumberFieldWitnessReductionProp) :
    UniformHomogeneousArithmeticHeightBound explicitUniformArithmeticFactor :=
  uniformHomogeneousArithmeticHeightBound_of_selection_and_reduction hB hBridge
    (numberFieldModelReduction_of_witnessReduction hW)

/-- Existence of a homogeneous arithmetic height bound (`w305037`) from uniform selection,
bridge, and model reduction. -/
theorem existsHomogeneousArithmeticHeightBound_of_selection_and_reduction
    (hB : SingleScaleUniformPrimeSelection singleScaleCutoff)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hNF : NumberFieldModelReductionProp explicitClearingMultiplier) :
    ExistsHomogeneousArithmeticHeightBoundProp :=
  fun a N d => ⟨_, uniformHomogeneousArithmeticHeightBound_of_selection_and_reduction
    hB hBridge hNF a N d⟩

end UniformHomogeneous

/-! ### Computability of Uniform Arithmetic Bounds (`P.M27943`, `P.M36610`) -/

section Computability

section PrimcodableHelpers
variable {α : Type} [Primcodable α]

private theorem computable_nat_add' {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x + g x :=
  (computable_natOps α f g hf hg).1

private theorem computable_nat_mul' {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x * g x :=
  (computable_natOps α f g hf hg).2.1

private theorem computable_nat_pow' {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x ^ g x :=
  (computable_natOps α f g hf hg).2.2.1

-- Project 11 · P.M27943 · lines 14–75
private theorem computable_nat_sub' {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_wittWeightedThreshold {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => wittWeightedThreshold (a x) (N x) :=
  computable_nat_add'
    (computable_nat_mul'
      (computable_nat_mul' (computable_nat_mul' (Computable.const 8) ha)
        (computable_nat_pow' hN (Computable.const 2)))
      (computable_nat_add' (computable_nat_mul' ha hN) (Computable.const 2)))
    (computable_nat_mul' (computable_nat_mul' (Computable.const 2) ha)
      (computable_nat_sub' hN (Computable.const 1)))

/-- Computability of `wittPrimeCutoff`. (`w208095`) -/
theorem computable_wittPrimeCutoff {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => wittPrimeCutoff (a x) (N x) (d x) :=
  computable_nat_mul'
    (computable_nat_mul' (Computable.const 2) (computable_nat_add' hd (Computable.const 1)))
    (computable_nat_add'
      (computable_nat_add' (computable_wittWeightedThreshold ha hN)
        (computable_nat_mul'
          (computable_nat_mul' (Computable.const 100)
            (computable_nat_pow' ha (Computable.const 2)))
          (computable_nat_pow' hN (Computable.const 4))))
      (Computable.const 5))

/-- Computability of `wittArithmeticFactor B nfBound cBound`. (`w939723`) -/
theorem computable_wittArithmeticFactor {B nfBound : ℕ → ℕ} {cBound : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable nfBound)
    (hc : Computable fun q : ℕ × ℕ × ℕ => cBound q.1 q.2.1 q.2.2)
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => wittArithmeticFactor B nfBound cBound (a x) (N x) (d x) := by
  have hs : Computable fun x => nfBound (wittPrimeCutoff (a x) (N x) (d x)) :=
    hO.comp (computable_wittPrimeCutoff ha hN hd)
  have hb := hB.comp hs
  exact computable_nat_mul' (hc.comp (ha.pair (hN.pair hd)))
    (computable_nat_add'
      (computable_nat_add' hb
        (computable_nat_mul' (computable_nat_add' hb (Computable.const 1)) hs))
      (Computable.const 1))

private theorem computable_resultantHouseFactor {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => resultantHouseFactor (a x) (N x) (d x) :=
  computable_nat_mul'
    (computable_nat_mul' (Computable.const 2)
      (computable_nat_pow' (computable_nat_add' hN (Computable.const 1)) (Computable.const 2)))
    (computable_nat_add' (computable_nat_add' (computable_nat_mul' ha hN) hN) (Computable.const 1))

private theorem computable_shiftChoiceBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => shiftChoiceBound (a x) (N x) (d x) :=
  computable_nat_add' hd
    (computable_nat_mul' hN (computable_nat_mul' ha (computable_nat_sub' hN (Computable.const 1))))

private theorem computable_shiftHeightFactor {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => shiftHeightFactor (a x) (N x) (d x) :=
  computable_nat_mul'
    (computable_nat_add' (computable_nat_mul' ha hN) (Computable.const 2))
    (computable_nat_add' (computable_nat_add' (computable_shiftChoiceBound ha hN hd) hd)
      (Computable.const 2))

private theorem computable_syzygyCoeffSlack {a N : α → ℕ} (ha : Computable a) (hN : Computable N) :
    Computable fun x => syzygyCoeffSlack (a x) (N x) :=
  computable_nat_add'
    (computable_nat_mul' hN (computable_nat_sub' (computable_nat_mul' ha hN) (Computable.const 1)))
    (computable_nat_mul' hN (computable_nat_mul' ha (computable_nat_sub' hN (Computable.const 1))))

private theorem computable_charPIrredAvoidanceConst {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) (hd : Computable d) :
    Computable fun x => charPIrredAvoidanceConst (a x) (N x) (d x) := by
  have hS : Computable fun x => rankPreservingScaleFactor (a x) (N x) :=
    computable_nat_mul'
      (computable_nat_mul' (Computable.const 64)
        (computable_nat_pow' (computable_nat_add' hN (Computable.const 1)) (Computable.const 6)))
      (computable_nat_pow' (computable_nat_add' (computable_nat_mul' ha hN) (Computable.const 1))
        (Computable.const 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    computable_nat_mul'
      (computable_nat_add' (computable_nat_mul' (Computable.const k) hN) (Computable.const 1))
      (computable_nat_add'
        (computable_nat_mul' (computable_nat_mul' (Computable.const k) ha) hN)
        (Computable.const 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    computable_nat_mul'
      (computable_nat_add' (computable_nat_sub' hN (Computable.const 1)) (Computable.const 1))
      (computable_nat_add' (computable_nat_mul' ha hN) (Computable.const 1))
  have hR : Computable fun x => wronskianMatrixCols (a x) (N x) :=
    computable_nat_add' hN1 (hcols 2)
  have hY : Computable fun x => syzygyMatrixCols (a x) (N x) :=
    computable_nat_add' hN1 hN1
  exact computable_nat_add'
    (computable_nat_mul'
      (computable_nat_mul' hd (computable_nat_add' (hcols 3) hR))
      (computable_nat_add' (computable_nat_add' (computable_nat_add' hS (hcols 3)) hR)
        (Computable.const 3)))
    (computable_nat_mul'
      (computable_nat_mul' hd (computable_nat_add' (hcols 2) hY))
      (computable_nat_add' (computable_nat_add' (computable_nat_add' hS (hcols 2)) hY)
        (Computable.const 3)))

end PrimcodableHelpers

-- Project 11 · P.M27943 · lines 78–112
private theorem computable_triple_projections :
    Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

/-- Primitive recursiveness / computability of `singleScaleCutoff`. (`w144059` / `P.M68965.w612099`) -/
theorem computable_singleScaleCutoff : Computable singleScaleCutoff := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec_pow
  exact (hpow.comp (.const 2)
    (hpow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))).to_comp

/-- Computability of `clearingHeightMultiplier cClear` whenever `cClear` is computable.
(`w689344`) -/
theorem computable_clearingHeightMultiplier (cClear : ℕ → ℕ → ℕ → ℕ)
    (hcClear : Computable fun q : ℕ × ℕ × ℕ => cClear q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => clearingHeightMultiplier cClear q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have hr := computable_resultantHouseFactor (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ =>
      modelHeightShiftMultiplier resultantHouseFactor q.1 q.2.1 q.2.2 :=
    computable_nat_add'
      (computable_nat_add'
        (computable_nat_add'
          (computable_nat_mul' hr
            (computable_nat_add' (computable_nat_add' (Computable.const 1) hN)
              (computable_shiftHeightFactor ha hN hd)))
          (Computable.const 1))
        (computable_shiftChoiceBound ha hN hd))
      (computable_shiftHeightFactor ha hN hd)
  have hs := computable_syzygyCoeffSlack ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ =>
      charPReductionAvoidanceConst resultantHouseFactor q.1 q.2.1 q.2.2 :=
    computable_nat_mul'
      (computable_nat_mul' hd
        (computable_nat_add' (computable_nat_mul' (Computable.const 2) hs) (Computable.const 2)))
      (computable_nat_add'
        (computable_nat_add'
          (computable_nat_mul' hr
            (computable_nat_add'
              (computable_nat_add' (computable_nat_add' (computable_nat_mul' ha hN) hN) ha)
              (Computable.const 6)))
          (computable_nat_mul' (Computable.const 2) hs))
        (Computable.const 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ =>
      fiveVarNormAvoidanceConst resultantHouseFactor q.1 q.2.1 q.2.2 :=
    computable_nat_mul' hd
      (computable_nat_add'
        (computable_nat_add' (Computable.const 1)
          (computable_nat_mul' (Computable.const 4)
            (computable_nat_mul' hN
              (computable_nat_mul' ha (computable_nat_sub' hN (Computable.const 1))))))
        (computable_nat_mul' (Computable.const 2)
          (computable_nat_mul' hr (computable_nat_add' hN (Computable.const 1)))))
  exact computable_nat_mul'
    (computable_nat_mul'
      (computable_nat_add'
        (computable_nat_add' hm
          (computable_nat_mul' hcClear (computable_nat_add' hm (Computable.const 1))))
        (Computable.const 1))
      (computable_nat_add'
        (computable_nat_add'
          (computable_nat_add' hg (computable_charPIrredAvoidanceConst ha hN hd)) hp)
        (Computable.const 1)))
    (computable_nat_add'
      (computable_nat_mul' (Computable.const 4) (computable_wittWeightedThreshold ha hN))
      (Computable.const 4))

/-- Unconditional computability of `explicitUniformArithmeticFactor`. -/
theorem computable_explicitUniformArithmeticFactor :
    Computable fun q : ℕ × ℕ × ℕ => explicitUniformArithmeticFactor q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have hClear : Computable fun q : ℕ × ℕ × ℕ => integralClearingConst q.1 q.2.1 q.2.2 :=
    computable_nat_mul' (Computable.const 100)
      (computable_nat_pow'
        (computable_nat_add' (computable_nat_add' (computable_nat_mul' ha hN) hd)
          (Computable.const 2))
        (Computable.const 3))
  exact computable_wittArithmeticFactor computable_singleScaleCutoff
    computable_nfBridgeCutoff_uncond
    (computable_clearingHeightMultiplier integralClearingConst hClear) ha hN hd

/-- Computable uniform homogeneous arithmetic height bound specification. (`w503365`) -/
def ComputableHomogeneousArithmeticHeightBoundProp : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧
    UniformHomogeneousArithmeticHeightBound A

/-- Pair-indexed computable homogeneous arithmetic height bound specification. (`w073837`) -/
def ComputablePairHomogeneousArithmeticHeightBoundProp : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
    ∀ a N d, HomogeneousArithmeticHeightBound a N d (A (a, N, d))

/-- Proof of `ComputableHomogeneousArithmeticHeightBoundProp` from uniform selection, bridge,
and model reduction. (`w236926`) -/
theorem computableHomogeneousArithmeticHeightBound_of_selection_and_reduction
    (hB : SingleScaleUniformPrimeSelection singleScaleCutoff)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hNF : NumberFieldModelReductionProp explicitClearingMultiplier) :
    ComputableHomogeneousArithmeticHeightBoundProp :=
  ⟨explicitUniformArithmeticFactor, computable_explicitUniformArithmeticFactor,
    uniformHomogeneousArithmeticHeightBound_of_selection_and_reduction hB hBridge hNF⟩

-- Project 11 · P.M36610 · lines 73–86
/-- Pair-indexed computable homogeneous bound (`w902140`). -/
theorem computablePairHomogeneousArithmeticHeightBound_of_selection_and_reduction
    (hB : SingleScaleUniformPrimeSelection singleScaleCutoff)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hNF : NumberFieldModelReductionProp explicitClearingMultiplier) :
    ComputablePairHomogeneousArithmeticHeightBoundProp :=
  let ⟨A, hA, hc⟩ :=
    computableHomogeneousArithmeticHeightBound_of_selection_and_reduction hB hBridge hNF
  ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => hc a N d⟩

end Computability

/-! ### Explicit Exponent `ArithmeticHeightProp` and Curve Height Corollaries (`P.M10611`) -/

section ExplicitExponentAssembly

-- Project 11 · P.M10611 · lines 29–34
/-- `1 ≤ modelHeightParam G α β lam` for every number field `F`. (`w777673`) -/
theorem one_le_modelHeightParam {F : Type} [Field F] [NumberField F]
    (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F) :
    1 ≤ modelHeightParam G α β lam := by
  have h₁ : 0 ≤ bivariatePolyHeight G := bivariatePolyHeight_nonneg G
  have h₂ : 0 ≤ mvPolyHeight lam := mvPolyHeight_nonneg lam
  unfold modelHeightParam
  linarith [absoluteLogHeight_nonneg α, absoluteLogHeight_nonneg β, log_abs_discr_nonneg F]

-- Project 11 · P.M10611 · lines 76–112
/-- Split additive prime-selection cutoff at `(10 * d, 1, 2, extendedSize (cutoffNfBridge a N d))`.
(`w989985`) -/
def splitAdditiveCutoff (a N d : ℕ) : ℕ :=
  explicitGrowth 2 (amplifiedCutoffArg (10 * d) 1 2 (extendedSize (cutoffNfBridge a N d)))

/-- Split multiplicative prime-selection cutoff at
`(10 * d, 1, 2, extendedSize (cutoffNfBridge a N d))`. (`w560409`) -/
def splitMultCutoff (a N d : ℕ) : ℕ :=
  amplifiedCutoffMultiplier (10 * d) 1 2 (extendedSize (cutoffNfBridge a N d))

/-- Number-field prime selection bound with separated `(J₀, Q)` thresholds derived from
`NumberFieldBridgeProp`, `PointwiseTransfer`, and `SplitPreliminarySelectionProp`. (`w166170`) -/
theorem numberFieldPrimeSelection_of_splitPreliminary
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp)
    (a N d : ℕ) (hd : 1 ≤ d) :
    NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (wittPrimeCutoff a N d)
      (max (max (splitAdditiveCutoff a N d) (splitMultCutoff a N d))
        ((10 ^ 4 * cutoffNfBridge a N d ^ 8 * (splitMultCutoff a N d + 1)) ^ 2))
      ((splitMultCutoff a N d + 1 + 1) * cutoffNfBridge a N d) := by
  have h5 := five_le_wittPrimeCutoff a N d
  have h5d := five_mul_le_wittPrimeCutoff a N d
  have hCut : wittPrimeCutoff a N d ≤ cutoffNfBridge a N d :=
    le_trans (Nat.le_self_pow (by norm_num) _) (hBridge.1 _)
  have hPow8 : cutoffNfBridge a N d ≤ cutoffNfBridge a N d ^ 8 :=
    Nat.le_self_pow (by norm_num) _
  have hExt : 1000 * cutoffNfBridge a N d ≤ extendedSize (cutoffNfBridge a N d) := by
    unfold extendedSize; omega
  have hι : Fintype.card (ExtendedVariables (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (ExtendedRelations (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := hPrelim (ExtendedVariables (Fin 5 × Fin d) Unit 1)
    (ExtendedRelations (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (extendedSize (cutoffNfBridge a N d)) (by omega) (by omega)
    (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := hTransfer (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (cutoffNfBridge a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact hBridge.2 d (Fin 5) (Fin 2) 2 1 (wittPrimeCutoff a N d) _ _
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) hC

-- Project 11 · P.M10611 · lines 113–144
/-- Derives `ArithmeticHeightBound a N d (explicitClearingMultiplier a N d * (Q + 1) : ℕ) J₀`
from `IntegralReductionBoundProp explicitClearingMultiplier` and `NumberFieldPrimeSelectionBound`.
(`w654211`) -/
theorem arithmeticHeightBound_of_integralReduction_and_primeSelection
    (hRed : IntegralReductionBoundProp explicitClearingMultiplier)
    {a N d J₀ Q : ℕ}
    (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (wittPrimeCutoff a N d) J₀ Q) :
    ArithmeticHeightBound a N d (explicitClearingMultiplier a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (one_le_modelHeightParam G α β lam)
  change absoluteLogHeight t ≤
    ((explicitClearingMultiplier a N d * (Q + 1) : ℕ) : ℝ) * modelHeightParam G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hM0 : (0 : ℝ) ≤
      ((explicitClearingMultiplier a N d * (Q + 1) : ℕ) : ℝ) * modelHeightParam G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have hJt : (J₀ : ℝ) ≤ absoluteLogHeight t := by linarith
  have hc : ((explicitClearingMultiplier a N d * (Q + 1) : ℕ) : ℝ) *
      modelHeightParam G α β lam < absoluteLogHeight t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, G₀, m0, z, τ0, M, hJ0, hJQ, hτ0, hz, hρ, hnx, hγ, hMne, hMk, hp⟩ :=
    hRed a N d J₀ Q F hd G α β lam hD s t hst hc hJt
  obtain ⟨p, _, σ, hMp, hkp, -, hvan⟩ := hO F hd J z (fiveVarRelation G₀ m0) (fun _ => 0)
    (fun _ => wittWeightedThreshold a N + 1) (fun l => τ0 * fiveVarWeight a l)
    (fun _ => d * wittWeightedThreshold a N * τ0) M hJ0 hJQ hz hρ
    (fun _ _ => ⟨le_trans (wittWeightedThreshold_succ_le_wittTotalWeightBound a N)
      (wittTotalWeightBound_le_wittPrimeCutoff a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hτ0, hγ⟩)
    hMne hMk
  have hk : wittTotalWeightBound a N < p :=
    lt_of_le_of_lt (wittTotalWeightBound_le_wittPrimeCutoff a N d) hkp
  obtain ⟨Pprod, hmem, hnz⟩ := product_witt_auxiliary a N d (wittPrimeCutoff a N d) p σ G₀ m0 z τ0
    hτ0 (two_mul_mul_wittTotalWeightBound_le_wittPrimeCutoff a N d) fun i => by
      obtain ⟨α', β', lam', hform, hfm, hres01, hresz, hz0, hm0, hrel⟩ := hp p (σ i) hMp hkp
      exact singlePlaceWittAuxiliary_holds a N p hk (G₀.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' lam' hform hfm hres01 hresz hz0 hm0 hrel
  exact hnz (hvan Pprod hmem)

-- Project 11 · P.M10611 · lines 145–165
/-- Explicit polynomial-in-`X` `PowBound` estimates on `explicitGrowth` and
`amplifiedCutoffMultiplier` at `(10 * d, 1, 2, k)`. (`w137123`) -/
theorem powBound_splitCutoffs {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X)
    (hk : PowBound X 288 (2 * k + 2)) :
    PowBound X (3100000000000000 * d)
        (explicitGrowth 2 (amplifiedCutoffArg (10 * d) 1 2 k)) ∧
      PowBound X (154000000 * d) (amplifiedCutoffMultiplier (10 * d) 1 2 k) := by
  have h30 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : PowBound X (527040 * d) (amplificationFactor (10 * d) 1 2 k) :=
    (hk.pow _).mono h2 (by omega)
  have hE : PowBound X 4608 (inputScale 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := powBound_auxiliaryHeight hd hX hE
  have ho : growthParameter 2 * 530 = 1198860 := by
    unfold growthParameter orderCutoff
    norm_num
  unfold amplifiedCutoffMultiplier amplifiedCutoffArg scaledCutoffArg cutoffLocalMultiplier
    explicitGrowth
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize amplificationFactor (10 * d) 1 2 k = R at hR ⊢
  generalize auxiliaryHeight (50 * d) 2 (inputScale 1 k) = D at hD ⊢
  have hm := (PowBound.const (a := 100) h30 2 (by norm_num)).mul
    (((hR.succ h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul
      ((PowBound.const (a := 3) h30 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).succ h2).mul hR).mono h2 (by omega)⟩

-- Project 11 · P.M10611 · lines 167–192
/-- Main arithmetic assembly theorem (`P.M10611` line 167): derives `ArithmeticHeightProp` from
`NumberFieldBridgeProp nfBridgeCutoff`, `IntegralReductionBoundProp explicitClearingMultiplier`,
`PointwiseTransfer`, and `SplitPreliminarySelectionProp`. (`w238596`) -/
theorem arithmetic_height_of_bridge_and_selection
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hRed : IntegralReductionBoundProp explicitClearingMultiplier)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp) :
    ArithmeticHeightProp := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := cutoffNfBridgeBounds_holds a N d ha hN hd1
  have hc := clearingMultiplierBound_holds a N d ha hN hd1
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have hcast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨hJ, hQ⟩ : PowBound _ _ (splitAdditiveCutoff a N d) ∧
      PowBound _ _ (splitMultCutoff a N d) :=
    powBound_splitCutoffs hd1 hX ⟨hk⟩
  have h := arithmeticHeightBound_of_integralReduction_and_primeSelection hRed
    (numberFieldPrimeSelection_of_splitPreliminary hBridge hTransfer hPrelim a N d hd1)
    F hd G α β lam hD s t hst
  rw [hcast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX hJ hQ ⊢
  generalize splitAdditiveCutoff a N d = J at hJ h
  generalize splitMultCutoff a N d = Q at hQ h
  generalize cutoffNfBridge a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : PowBound X 36 K := ⟨hK⟩
  have hS := (((PowBound.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul
    (hK'.pow 8)).mul (hQ.succ h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (one_le_modelHeightParam G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((PowBound.mk hc).mul ((((hQ.succ h2).succ h2).mul hK').succ h2)).mono h2
      (by omega)).le
  · exact max_le (max_le (hJ.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
      (hS.mono h2 (by omega)).le

/-- Variant of `arithmetic_height_of_bridge_and_selection` accepting
`NumberFieldWitnessReductionProp` as a hypothesis (`P.M72736`), from which `IntegralReductionBoundProp` is derived. -/
theorem arithmetic_height_of_witness_bridge_and_selection
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hW : NumberFieldWitnessReductionProp)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp) :
    ArithmeticHeightProp :=
  arithmetic_height_of_bridge_and_selection hBridge (integralReductionBound_of_witnessReduction hW)
    hTransfer hPrelim

end ExplicitExponentAssembly

/-! ### Superelliptic, Smooth Plane, and Coordinate Height Corollaries (`P.M10611` lines 208–268) -/

section CurveCorollaries

-- Project 11 · P.M40876 · line 36 & P.M92723 · lines 11–21
/-- Admissibility condition for superelliptic curves `s ^ N = f(t)` of degree `m` with `2 ≤ N` and `m ≡ 0` or `−1 (mod N)`, where `a = ⌈m / N⌉` satisfies `3 ≤ a * (N - 1)`. (`w732003`) -/
def SuperellipticCurveCondition (N m : ℕ) : Prop :=
  2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

/-- Explicit arithmetic height bound for rational points on superelliptic curves `s ^ N = f(t)`.
(`w443143`) -/
def SuperellipticHeightBoundProp : Prop :=
  ∀ N m d : ℕ, SuperellipticCurveCondition N m →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
        absoluteLogHeight t ≤
          (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) *
            (1 + polyHeight f + Real.log |(discr F : ℝ)|) +
          (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

/-- Explicit arithmetic height bound for rational points on smooth projective plane curves of
degree `N ≥ 4`. (`w906751`) -/
def SmoothPlaneHeightBoundProp : Prop :=
  ∀ N d : ℕ, 4 ≤ N →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ G : MvPolynomial (Fin 3) F, IsSmoothPlaneCurve N G →
        ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
          absoluteLogHeight (P j / P i) ≤
            (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) *
              (1 + mvPolyHeight G + Real.log |(discr F : ℝ)|) +
            (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

-- Project 11 · P.M10611 · lines 208–233
/-- Superelliptic height bound (`w604577`) derived from `ArithmeticHeightProp`,
`superellipticModelSpec_holds`, and `height_transfer`. -/
theorem superellipticHeightBound_of_arithmetic (hArith : ArithmeticHeightProp) :
    SuperellipticHeightBoundProp := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf hfm s t hst
  obtain ⟨G, α, β, lam, hD, hS, hEval⟩ :=
    superellipticModelSpec_holds N m a F hN ha hm f hf hfm
  have hT := hArith a N d F hd G α β lam hD s t (hEval s t hst)
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d :=
      Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ polyHeight f := polyHeight_nonneg f
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine height_transfer hX hH (log_abs_discr_nonneg F) (by positivity)
    (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [absoluteLogHeight_nonneg t])
    (one_le_pow₀ (by linarith)))

-- Project 11 · P.M10611 · lines 235–267
/-- Smooth plane curve height bound (`w205797`) derived from `ArithmeticHeightProp`,
`smoothPlaneModelSpec_holds`, and `height_transfer`. -/
theorem smoothPlaneHeightBound_of_arithmetic (hArith : ArithmeticHeightProp) :
    SmoothPlaneHeightBoundProp := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hPts⟩ := smoothPlaneModelSpec_holds N F hN G hG
  have hT := hArith 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ mvPolyHeight G := mvPolyHeight_nonneg G
  have hL := log_abs_discr_nonneg F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNd : (15 : ℝ) * N ≤ 15 * N * d :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT hNd ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hX6 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hPts P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · exact height_transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [absoluteLogHeight_nonneg t])))

/-- Superelliptic height bound derived directly from `NumberFieldBridgeProp`,
`IntegralReductionBoundProp`, `PointwiseTransfer`, and `SplitPreliminarySelectionProp`. -/
theorem superellipticHeightBound_of_bridge_and_selection
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hRed : IntegralReductionBoundProp explicitClearingMultiplier)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp) :
    SuperellipticHeightBoundProp :=
  superellipticHeightBound_of_arithmetic
    (arithmetic_height_of_bridge_and_selection hBridge hRed hTransfer hPrelim)

/-- Smooth plane curve height bound derived directly from `NumberFieldBridgeProp`,
`IntegralReductionBoundProp`, `PointwiseTransfer`, and `SplitPreliminarySelectionProp`. -/
theorem smoothPlaneHeightBound_of_bridge_and_selection
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hRed : IntegralReductionBoundProp explicitClearingMultiplier)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp) :
    SmoothPlaneHeightBoundProp :=
  smoothPlaneHeightBound_of_arithmetic
    (arithmetic_height_of_bridge_and_selection hBridge hRed hTransfer hPrelim)

/-- Coordinate height bound for plane curves of genus at least `2` derived from
`ChangeOfModelProp`, `NumberFieldBridgeProp`, `IntegralReductionBoundProp`,
`PointwiseTransfer`, and `SplitPreliminarySelectionProp`. -/
theorem coordinateHeightBound_of_model_and_bridge_and_selection
    (hModel : ChangeOfModelProp)
    (hBridge : NumberFieldBridgeProp nfBridgeCutoff)
    (hRed : IntegralReductionBoundProp explicitClearingMultiplier)
    (hTransfer : PointwiseTransfer)
    (hPrelim : SplitPreliminarySelectionProp) :
    CoordinateHeightBoundProp :=
  coordinate_height_bound_of_model_and_arithmetic hModel
    (arithmetic_height_of_bridge_and_selection hBridge hRed hTransfer hPrelim)

end CurveCorollaries

end MordellPlaneCurvesReading.Arith
