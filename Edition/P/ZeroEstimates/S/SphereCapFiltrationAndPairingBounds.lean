/- Reading edition
Defines sphere cap data and its projective filtration, then establishes degree, local
pairing, fiber approximation, Gram pairing, and squared norm bounds.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.S.ScaledReducedProjectiveFiltration
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.ZeroEstimates.C.CapPairingsAboveUpperEndpoint
public import P.ZeroEstimates.C.CapRootAndZeroPairings
public import P.ZeroEstimates.C.CapApproximationAndLocalPairing
public import P.ZeroEstimates.C.CapGramLowerBound
public import P.ZeroEstimates.C.CapCoordinateNormBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure SphereCapData (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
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

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p)

abbrev Y : SampleDomain → ResidueVector w.D (AlgNumbers (.inr ())) := D.transfer16.U (.inr ())

def projectiveFiltration : ProjectiveFiltration (primeFrobeniusData p.1.P) (w.A.res p.1.P).M := (w.res p).normalizedProjectiveFiltration D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal

def point2 (v : C) : OnePoint (algClosureZMod p.1.P) := ((p.1.ι (D.transfer16.τ • D.ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))

def shiftedX (v : C) : SampleDomain → ResidueVector w.D N := w.shiftByIntegralVector 1 D.transfer16.X fun o => D.ul v * w.galoisIntegerLift 1 D.Y o

def hDigitSumMem : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inr ()), τ'))

def baseWeightMass : ℝ := ∑ τ', totalWeight5 sc.n (D.transfer16.a (none, τ'))

def baseAndLeftWeightMass : ℝ := D.baseWeightMass + ∑ γ : σ₀, ∑ τ', totalWeight5 sc.n (D.transfer16.a (some (.inl γ), τ'))

def o (data3 : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def hThirdOpposite (data3 : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def toSetup5 : ScaleData4.Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p := { D with }

variable {D}

abbrev stepFiber {Γ : Type} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) (Z : SampleDomain → Γ) : (w.A.res p.1.P).M.F :=
  partitionValue (w.A.res p.1.P) Z

variable (D)

theorem hasFiniteDegree : D.projectiveFiltration.HasFiniteDegree2 :=
  (w.res p).scaledReduced_hasFiniteDegree D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal

theorem tail_moment_le_pairing_infty_sub_degree (t : ℝ≥0) (hOneLeT4 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.hDigitSumMem - D.o ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.stepFiber D.Y) D.projectiveFiltration - D.projectiveFiltration.degree4 :=
  D.toSetup5.tail_moment_le_pairing_infty_sub_degree t hOneLeT4 ht ht'

theorem localPairing_root_lower (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseAndLeftWeightMass - D.o ≤ ProjectiveFiltration.localPairing (D.point2 v) (t • D.stepFiber fun o => (D.shiftedX v o, D.transfer16.T₀ o)) D.projectiveFiltration :=
  D.toSetup5.localPairing_root_lower v t ht

theorem extension_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseWeightMass - D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.stepFiber D.transfer16.X) D.projectiveFiltration :=
  D.toSetup5.extension_zero t ht

theorem local_pairing_sub_degree_lower_bound (t : ℝ≥0) (hOneLeT4 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.stepFiber D.transfer16.X) D.projectiveFiltration - D.projectiveFiltration.degree4 :=
  D.toSetup5.local_pairing_sub_degree_lower_bound t hOneLeT4 ht ht'

theorem dist_generic_fiber_reduce_le_approx_error (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.transfer16.τ • u) = p.1.ι (D.transfer16.τ • D.ul v)) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x) :
    dist (D.projectiveFiltration.eval2 (D.point2 v)) (w.restrictValue p x) ≤ D.hThirdOpposite :=
  D.toSetup5.dist_generic_fiber_reduce_le_approx_error u hu hh v huv V₀ hLoc20 hpr x hx

theorem localPairing_lower_of_good (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.transfer16.τ • u) = p.1.ι (D.transfer16.τ • D.ul v)) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.transfer16.betaScale2) :
    t * norm2 (w.restrictValue p x) ^ 2 - t * (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) ≤ ProjectiveFiltration.localPairing (D.point2 v) (t • w.restrictValue p x) D.projectiveFiltration :=
  D.toSetup5.localPairing_lower_of_good u hu hh v huv V₀ hLoc20 hpr x hx t ht

theorem gram_coord_lower_bound (B : SignedDigitExpansion) (hB : B.Is fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o)) :
    -(D.baseAndLeftWeightMass + D.hDigitSumMem) - D.o / (g.β * sc.T ^ 2) ≤
      pairing2 D.projectiveFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (w.restrictValue p (B.neg2 w.W))) :=
  D.toSetup5.gram_coord_lower_bound B hB

theorem degree_le2 : D.projectiveFiltration.degree4 ≤ (D.cur.k * D.transfer16.D₁ + D.cur.err) / (D.cur.k * D.transfer16.betaScale2) := by
  have hA : 0 ≤ D.transfer16.betaScale2 := le_trans g.betaPos.le D.transfer16.betaLower
  have h1 := (w.res p).degree_scaledReduction_le D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.degree_le2 (by positivity))

theorem normSq_coord_le_of_good (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x) :
    norm2 D.projectiveFiltration ^ 2 ≤ norm2 (w.restrictValue p x) ^ 2 + (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.toSetup5.normSq_coord_le_of_good u hu hh V₀ hLoc20 hpr x hx

theorem normSq_coord_le_of_swap (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ)) D.transfer16.V x) :
    norm2 D.projectiveFiltration ^ 2 ≤ norm2 (w.restrictValue p x) ^ 2 + (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.toSetup5.normSq_coord_le_of_swap x hx

end SphereCapData

end ZeroEstimates.Field.Quantitative2.LowerBound
