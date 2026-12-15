/- Reading edition
Defines cap data bundling a perturbation profile, balanced witness and house and order
bounds, with derived coordinates, model points, shifted inputs, base and tail moments, and
error scales 20βT^(−20) and 4T^(−9).
-/

module
public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.S.ScaledReducedProjectiveFiltration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure SphereCapData (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) where
  transfer16 : ProfilePerturbationData w sc g c σ₀ Unit bound12 indexType2 N AlgNumbers
  width_params_exist : w.HasBalancedWitness c sc g
  hThousandLeC2 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : IntegerShiftWitness transfer16 F
  lo : ℝ
  hi : ℝ
  lamLower : g.β ≤ lo
  lo_le : lo ≤ hi
  upper_scale_le : hi ≤ g.β * sc.T ^ 2
  joinShiftedUnit : transfer16.UnitIntervalModel lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  ul_base_zero : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (transfer16.τ • ul v)
  off : ∀ v v', transfer16.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  houseBound3 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, S.res.filtrationDefect cur.D.supportFiltration ((p.1.ι (transfer16.τ • ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

abbrev Y : SampleDomain → ResidueVector w.D (AlgNumbers (.inr ())) := D.transfer16.U (.inr ())

def projectiveFiltration : ProjectiveFiltration (primeFrobeniusData p.1.P) S.R := S.res.normalizedProjectiveFiltration D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal

def point2 (v : C) : OnePoint (algClosureZMod p.1.P) := ((p.1.ι (D.transfer16.τ • D.ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))

def shiftedX (v : C) : SampleDomain → ResidueVector w.D N := w.shiftByIntegralVector 1 D.transfer16.X fun o => D.ul v * w.galoisIntegerLift 1 D.Y o

def hDigitSumMem : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inr ()), τ'))

def baseWeightMass : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (none, τ'))

def baseAndLeftWeightMass : ℝ := D.baseWeightMass + ∑ γ : σ₀, ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inl γ), τ'))

def o (data4 : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def hThirdOpposite (data4 : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev stepFiber {Γ : Type} (data4 : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) (Z : SampleDomain → Γ) : S.R.F := S.stepFiber Z

variable (D)

theorem hasFiniteDegree : D.projectiveFiltration.HasFiniteDegree2 :=
  S.res.scaledReduced_hasFiniteDegree D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal

end SphereCapData

end ZetaTheory.SmallDigitFold
