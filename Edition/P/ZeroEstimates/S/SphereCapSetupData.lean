/- Reading edition
Defines the data for sphere cap estimates, including an integer shift witness, residue
points, a projective filtration, weight moments and approximation errors.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.S.ScaledReducedProjectiveFiltration

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure Data2 (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (p : Place2 L) where
  transfer16 : ProfilePerturbationData w sc g c σ₀ Unit bound12 indexType2 N AlgNumbers
  width_params_exist : w.HasBalancedWitness c sc g
  hThousandLeC : 1000 ≤ c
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
  ord : ∀ v q, (w.res p).filtrationDefect cur.D.supportFiltration ((p.1.ι (transfer16.τ • ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace Data2

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p)

abbrev Y : SampleDomain → ResidueVector w.D (AlgNumbers (.inr ())) := D.transfer16.U (.inr ())

def projectiveFiltration : ProjectiveFiltration (primeFrobeniusData p.1.P) (w.A.res p.1.P).M := (w.res p).normalizedProjectiveFiltration D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal

def point2 (v : C) : OnePoint (algClosureZMod p.1.P) := ((p.1.ι (D.transfer16.τ • D.ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))

def shiftedX (v : C) : SampleDomain → ResidueVector w.D N := w.shiftByIntegralVector 1 D.transfer16.X fun o => D.ul v * w.galoisIntegerLift 1 D.Y o

def hDigitSumMem : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inr ()), τ'))

def baseWeightMass : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (none, τ'))

def baseAndLeftWeightMass : ℝ := D.baseWeightMass + ∑ γ : σ₀, ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inl γ), τ'))

def o (data3 : Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def hThirdOpposite (data3 : Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev stepFiber {Γ : Type} (D : Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) (Z : SampleDomain → Γ) : (w.A.res p.1.P).M.F :=
  partitionValue (w.A.res p.1.P) Z

end Data2

end ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4
