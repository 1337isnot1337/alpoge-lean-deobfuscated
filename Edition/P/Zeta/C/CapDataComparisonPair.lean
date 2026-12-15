/- Reading edition
Defines goodness predicates for points relative to cap data, including a swapped variant,
and a structure pairing two cap data with matching inputs, scale comparisons and good
reduced points.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}

def ControlledApprox (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : SampleDomain → 𝓞 L, Loc V₀ ∧ prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x

def IsGoodSwappedPoint (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) (x : w.W.M.F) : Prop :=
  w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ)) D.transfer16.V x

end SphereCapData

structure CapDataPair (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt}
    {p : Place2 L} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) where
  D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S
  E : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S
  X_eq : E.transfer16.X = D.transfer16.X
  dataEq : E.Y = D.Y
  degree_eq : E.transfer16.T₀ = D.transfer16.T₀
  hCoeffEq23 : E.ul = D.ul
  hAuxEq5 : E.c₀ = D.c₀
  sizeBound4 : D.transfer16.betaScale2 = g.β
  hActivity : E.transfer16.betaScale2 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : algClosureZMod p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.transfer16.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.transfer16.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  pairwise_first_rows_independent : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  zeroWitness : ∀ v, D.ControlledApprox (D.ul v) (xs v)
  us : C → w.W.M.F
  witness12 : ∀ v, E.ControlledApprox (D.ul v) (us v)
  reduced_first_norm_eq_base : ∀ v, norm2 (S.reduce2 (xs v)) = norm2 (S.reduce2 (xs D.c₀))
  reduced_second_norm_eq_base : ∀ v, norm2 (S.reduce2 (us v)) = norm2 (S.reduce2 (us D.c₀))
  inner_eq_integral_mul : ∀ v, pairing2 (S.reduce2 (xs v)) (S.reduce2 (us v)) = pairing2 (S.reduce2 (xs D.c₀)) (S.reduce2 (us D.c₀))
  u' : w.W.M.F
  offset12 : E.IsGoodSwappedPoint u'
  v₁ : C
  eps3 : ℝ
  hThetaZeroNonneg : 0 ≤ eps3
  hGramS : pairing2 (S.reduce2 (us v₁)) (E.stepFiber E.transfer16.X) ≤ E.hDigitSumMem + eps3
  firstPoint : w.W.M.F
  hSymm : w.W.M.F
  hQuantDX : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (partitionValue w.W D.transfer16.X)
  hQuantXB : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData firstPoint
  hQuantDY : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (partitionValue w.W D.Y)
  hQuantYB : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData hSymm
  hOppDX : Filtration2.IsOpposite (partitionValue w.W D.transfer16.X) firstPoint
  hOppDY : Filtration2.IsOpposite (partitionValue w.W D.Y) hSymm
  hCancelDX : Filtration2.CancelsOnSteps (partitionValue w.W D.transfer16.X) firstPoint (xs D.c₀)
  hCancelDXU : Filtration2.CancelsOnSteps (partitionValue w.W D.transfer16.X) firstPoint u'
  hCancelDY : Filtration2.CancelsOnSteps (partitionValue w.W D.Y) hSymm (xs D.c₀)
  hCancelDYU : Filtration2.CancelsOnSteps (partitionValue w.W D.Y) hSymm u'
  hGramDX : pairing2 (xs D.c₀) (partitionValue w.W D.transfer16.X) ≤ D.baseWeightMass + eps3
  hGramDY : pairing2 (xs D.c₀) (partitionValue w.W D.Y) ≤ D.hDigitSumMem + eps3
  hGramUDX : pairing2 u' (partitionValue w.W D.transfer16.X) ≤ E.hDigitSumMem + eps3
  hGramUDY : pairing2 u' (partitionValue w.W D.Y) ≤ E.baseWeightMass + eps3
  abs_norm_sq_updated_sub_scaled_le : |norm2 (S.reduce2 u') ^ 2 - norm2 (S.reduce2 (us D.c₀)) ^ 2| ≤ eps3
  coords4 : ℝ
  hOneLeScale6 : 1 ≤ coords4
  upper_scale_le : D.hi ≤ g.β * coords4 ∧ E.hi ≤ g.β * coords4
  hHiScale : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * coords4 ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * coords4
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ coords4 ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ coords4 ^ 3
  norm_le_of_boundedBy : norm2 (S.reduce2 (xs D.c₀)) ^ 2 ≤ coords4 ∧ norm2 (S.reduce2 (us D.c₀)) ^ 2 ≤ coords4 ∧ norm2 (S.reduce2 u') ^ 2 ≤ coords4
  hEtaInvLe : g.η⁻¹ ≤ coords4
  scaleEta_pos_le_one : g.η ≤ 1
  mass_le_one : D.baseAndLeftWeightMass ≤ coords4 ∧ D.hDigitSumMem ≤ coords4 ∧ D.baseWeightMass ≤ coords4 ∧ E.baseAndLeftWeightMass ≤ coords4 ∧ E.hDigitSumMem ≤ coords4 ∧ E.baseWeightMass ≤ coords4
  hScaleLeT : coords4 ≤ sc.T ^ ((1 : ℝ) / 10)
  norm_from_zero_filtration_eq : norm2 (S.stepFiber D.transfer16.X) ^ 2 ≤ coords4 ∧ norm2 (S.stepFiber D.Y) ^ 2 ≤ coords4

end ZetaTheory.SmallDigitFold
