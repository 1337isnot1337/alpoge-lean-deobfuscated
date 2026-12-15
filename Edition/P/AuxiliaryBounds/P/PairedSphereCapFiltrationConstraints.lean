/- Reading edition
Defines paired cap data, reduced point families, reference squared norms, and quantitative
inequalities constraining a projective filtration through local pairings and a Gram bound.
-/

module
public import P.AuxiliaryBounds.S.SphereCapOrderBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}

def ControlledApprox (D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : SampleDomain → 𝓞 L, Loc V₀ ∧ prob (fun o => V₀ o ≠ D.frame4.V none o + u * D.frame4.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.IsGoodCombinedPoint sc D.frame4.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.frame4.U γ)) x

def IsAdmissibleWithSwappedWeights (D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p) (x : w.W.M.F) : Prop :=
  w.IsGoodCombinedPoint sc (D.frame4.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.frame4.τ) (some (.inr ()), D.frame4.τ)) D.frame4.V x

end CapData

structure PairedCapData (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (Nodes Grid : Type) [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (p : Place2 L) where
  D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p
  E : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p
  X_eq : E.frame4.X = D.frame4.X
  hYEq10 : E.Y = D.Y
  hTZeroEq : E.frame4.T₀ = D.frame4.T₀
  hCoeffEq23 : E.ul = D.ul
  hAuxEq5 : E.c₀ = D.c₀
  hBetaEq7 : D.frame4.betaScale2 = g.β
  cardBound : ℝ
  cardBound_ge_hundred : 100 ≤ cardBound
  T_eq : sc.T = cardBound ^ 30
  B : SignedDigitExpansion
  hB : B.Is fun o => (D.frame4.X o, D.frame4.T₀ o, D.Y o)
  expansion4 : SignedDigitExpansion
  hBX : expansion4.Is D.frame4.X
  expansionY : SignedDigitExpansion
  matrixIs : expansionY.Is D.Y
  xs : C → w.W.M.F
  hRel13 : ∀ v, D.ControlledApprox (D.ul v) (xs v)
  us : C → w.W.M.F
  update_spec : ∀ v, E.ControlledApprox (D.ul v) (us v)
  u' : w.W.M.F
  hEval23 : E.IsAdmissibleWithSwappedWeights u'
  reduced_first_norm_eq_base : ∀ v, norm2 (w.restrictValue p (xs v)) = norm2 (w.restrictValue p (xs D.c₀))
  reduced_second_norm_eq_base : ∀ v, norm2 (w.restrictValue p (us v)) = norm2 (w.restrictValue p (us D.c₀))
  inner_eq_integral_mul : ∀ v, pairing2 (w.restrictValue p (xs v)) (w.restrictValue p (us v)) = pairing2 (w.restrictValue p (xs D.c₀)) (w.restrictValue p (us D.c₀))
  norm_sq_pulled_le : norm2 (w.restrictValue p (xs D.c₀)) ^ 2 ≤ cardBound ^ 6
  norm_sq_scaled_le : norm2 (w.restrictValue p (us D.c₀)) ^ 2 ≤ cardBound ^ 6
  norm_sq_updated_le : norm2 (w.restrictValue p u') ^ 2 ≤ cardBound ^ 6
  tolerance2 : ℝ
  hErrorNonneg20 : 0 ≤ tolerance2
  hErrorBound14 : tolerance2 ≤ cardBound ^ (-145 : ℤ)
  abs_norm_sq_updated_sub_scaled_le : |norm2 (w.restrictValue p u') ^ 2 - norm2 (w.restrictValue p (us D.c₀)) ^ 2| ≤ tolerance2
  mass_le_one : norm2 (w.restrictValue p (us D.c₀)) ^ 2 ≤ E.baseAndLeftWeightMass + tolerance2
  moments_le_norm_sq_scaled : E.baseAndLeftWeightMass + E.hDigitSumMem ≤ norm2 (w.restrictValue p (us D.c₀)) ^ 2 + tolerance2
  gram_pulled_le_baseMoment : pairing2 (w.restrictValue p (xs D.c₀)) (D.residuePartitionElement D.frame4.X) ≤ D.baseMoment + tolerance2
  gram_updated_le_baseMoment : pairing2 (w.restrictValue p u') (D.residuePartitionElement D.Y) ≤ E.baseMoment + tolerance2
  hGramLower5 : -tolerance2 ≤ pairing2 (w.restrictValue p u') (w.restrictValue p (expansion4.neg2 w.W))
  negY : -(D.hDigitSumMem + tolerance2) ≤ pairing2 (w.restrictValue p (xs D.c₀)) (w.restrictValue p (expansionY.neg2 w.W))
  hFiltrationLe : Filtration2.IsOpposite (w.restrictValue p (B.top w.W)) (w.restrictValue p (B.neg2 w.W))
  hReducedOpposite : Filtration2.IsOpposite (w.restrictValue p (expansion4.top w.W)) (w.restrictValue p (expansion4.neg2 w.W))
  topOpposite : Filtration2.IsOpposite (w.restrictValue p (expansionY.top w.W)) (w.restrictValue p (expansionY.neg2 w.W))
  topNegRel : Filtration2.CancelsOnSteps (w.restrictValue p (expansionY.top w.W)) (w.restrictValue p (expansionY.neg2 w.W)) (w.restrictValue p u')
  hReducedCancels : Filtration2.CancelsOnSteps (w.restrictValue p (expansion4.top w.W)) (w.restrictValue p (expansion4.neg2 w.W)) (w.restrictValue p (xs D.c₀))
  baseMoment_le : E.baseMoment ≤ cardBound
  norm_sq_partition_X_le : norm2 (D.residuePartitionElement D.frame4.X) ^ 2 ≤ cardBound
  norm_sq_partition_Y_le : norm2 (D.residuePartitionElement D.Y) ^ 2 ≤ cardBound
  exists_threshold_order_infty_le : ∀ q, 2 * betaScaleIndex sc g ≤ q →
    (w.res p).filtrationDefect E.cur.D.supportFiltration OnePoint.infty q ≤ E.thetaError (6 * E.hThirdOpposite * √sc.T)

namespace PairedCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (S : PairedCapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.restrictValue p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.restrictValue p (S.us v)

def hPhiControl : ℝ := norm2 (S.Φ S.D.c₀) ^ 2

def baseNormSq : ℝ := norm2 (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.cardBound ^ (-40 : ℤ)).toNNReal

def capRadius : ℝ := g.β * S.cardBound ^ (-140 : ℤ)

def SatisfiesCapBounds (ζ : ProjectiveFiltration (primeFrobeniusData p.1.P) (w.A.res p.1.P).M) (loNN HI : ℝ≥0) (baseAndLeftWeightMass hDigitSumMem : ℝ) : Prop :=
  ζ.HasFiniteDegree2 ∧ norm2 ζ ^ 2 ≤ S.hPhiControl + S.cardBound ^ (-200 : ℤ) ∧
  (HI : ℝ) * hDigitSumMem - S.capRadius ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • S.E.residuePartitionElement S.E.Y) ζ - ζ.degree4 ∧
  (∀ v, (loNN : ℝ) * baseAndLeftWeightMass - S.capRadius ≤ ProjectiveFiltration.localPairing (S.E.point2 v) (loNN • S.E.residuePartitionElement fun o => (S.E.shiftedX v o, S.E.frame4.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * loNN : ℝ≥0) : ℝ) * S.hPhiControl - S.capRadius ≤ ProjectiveFiltration.localPairing (S.E.point2 v) ((S.δ * loNN) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (baseAndLeftWeightMass + hDigitSumMem) - S.capRadius ≤ HI * pairing2 ζ (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (w.restrictValue p (S.B.neg2 w.W)))

end PairedCapData

end ZeroEstimates.Field.Quantitative2.LowerBound
