/- Reading edition
Defines enlarged index sets, moduli and profiles for translated rectangle copies, together
with scaling conditions and structures for the input and resulting graded family.
-/

module
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.ZeroEstimates.R.RoundedPowerStageModuli
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def copyScale (g : ExtendedGridPoint) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev underlyingPrime (p : Place2 L) : ℕ := (p.1.P : ℕ)

def residueDegree3 (p : Place2 L) : ℕ := residueDegree2 L p.1.P (RingHom.ker p.1.ι)

abbrev CopyIndex2 (κ : Type) (Ps : Finset (Place2 L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def copyModulus {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) (T : ℝ) (n : ℕ) (q : κ → ℕ) : CopyIndex2 κ Ps n → ℕ :=
  Sum.elim q fun x => stageModulus (underlyingPrime x.1.1) (copyScale g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def copyProfile {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) :
    CopyIndex2 κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (rectangleFamily g σ n (iA x.2.1) (tA x.2.1) (lowerGridIndex g (iA x.2.1) (underlyingPrime x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').toBoundedStep

def copyIndex3 {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : CopyIndex2 κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def extendedGrid (g : ExtendedGridPoint) (T : ℝ) : ExtendedGridPoint :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def IsCompatibleRescaling (w : Setup2 L) (sc sc₂ : InfiniteDepthScaling) (g : ExtendedGridPoint) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.HasBalancedWitness c₂ sc₂ (extendedGrid g sc.T)

structure SphereCapInput (w : Setup2 L) (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L))
    (s : κ → Place2 L → ℝ) : Prop where
  hGood14 : w.HasBalancedWitness c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ tA α ∧ tA α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  exists_uniform_multiplier_of_lifts : Uniform2 (fun o α => (X α o, V α o))
  primeDivisors : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.supportedSet < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((tA α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure SphereCapExtension (w : Setup2 L) (c : ℕ) (sc sc₂ : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, SampleDomain → ResidueVector w.D (q α))
    (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) where
  targetType : Type
  [instFintype7 : Fintype targetType]
  [instDecidableEq7 : DecidableEq targetType]
  Z : SampleDomain → targetType
  exists_uniform_multiplier_of_lifts : Uniform2 (fun o => ((fun α => (X α o, V α o)), Z o))
  basePoint6 : w.W.M.F
  outputNode : InFixedPolar basePoint6
  fix : Invariant2 Z basePoint6
  norm_le_of_boundedBy : norm2 basePoint6 ≤ sc.T ^ 4
  approx : w.PathApproximation basePoint6 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [modulusNeZero : ∀ γ : CopyIndex2 κ Ps sc.n, NeZero (copyModulus (Ps := Ps) g sc.T sc.n q γ)]
  copyPoints : ∀ γ : CopyIndex2 κ Ps sc.n, SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g sc.T sc.n q γ)
  pointMap_inl : ∀ α, copyPoints (Sum.inl α) = X α
  pointMap_inr_factors : ∀ x, ∃ f : targetType → ResidueVector w.D (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, copyPoints (Sum.inr x) o = f (Z o)
  nondegenerate : Uniform2 (fun o => ((fun γ => copyPoints γ o), (fun α => V α o)))
  Λ : w.StructuralData sc₂ (CopyIndex2 κ Ps sc.n) (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) (sc₂.T ^ 5)⁻¹
  pointMap_decomposition : Λ.point2 copyPoints = w.combinedConjugateBoxSum J X ⊞₂ basePoint6
  hLowerBound7 : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end ZeroEstimates.Field.Quantitative2.LowerBound
