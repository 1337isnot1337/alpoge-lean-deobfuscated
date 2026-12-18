/- Reading edition
Defines a hypothesis bundle for a mixing step with weight profiles p, g, g′ and top, two
moduli q and q′, a parameter λ ≤ 1, scale window conditions, and existence of good
approximants. Field names left unchanged assert false mathematics. The field
`prime_power_scale_of_bounds` states admissibility of the scaling. The field
`width_params_exist` is a width inequality, not an existence statement. The field
`toBoundedStep` states the four profiles decrease. The field `tiles` states the four
profiles are band constant. The field `qq` states q′ times T to the tenth power does not
exceed q.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure ProfileTransferHypotheses (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (inducedMap : ExtendedGridPoint) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  lam_le_one : lam ≤ 1
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc
  width_params_exist : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  toBoundedStep : ZeroEstimates.IsDecreasingProfile sc.n p ∧ ZeroEstimates.IsDecreasingProfile sc.n g ∧ ZeroEstimates.IsDecreasingProfile sc.n g' ∧ ZeroEstimates.IsDecreasingProfile sc.n top
  tiles : inducedMap.IsBandConstant p ∧ inducedMap.IsBandConstant g ∧ inducedMap.IsBandConstant g' ∧ inducedMap.IsBandConstant top
  hGBinary2 : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  hGPrimeBinary : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  hTopBinary : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  hGLeGPrime : ∀ j μ, g j μ ≤ g' j μ
  hPLeLam : ∀ j μ, p j μ ≤ lam
  eq_lam_of_ne_zero : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  exists_good_modulus : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile sc.n a → inducedMap.IsBandConstant a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q a)) ∧
      (∃ ζ : CellStableFamily w sc q a, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q' a, PrimePowerApproximation.CellApproximationBounds ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  log_q_le : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
