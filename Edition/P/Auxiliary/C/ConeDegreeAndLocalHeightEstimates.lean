/- Reading edition
Adjust subspace degrees by adding local heights and filtration degrees by
subtracting local pairings. The four-point bound compares three valuation pairings
and a Laurent evaluation at c/a with the degree and norm terms at (1, −1).
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

def sizeLogCost (m : ℕ) : ℝ := m * Real.log (2 * m)
def denominatorProduct {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def clearDenominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((denominatorProduct t : ℚ) * t k i).num
def entriesBoundedBy {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def GridBounded {L : Type} [CompleteValuedLattice L] (y : Filtration2 L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def intPairToRat (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace ArithmeticModel
variable (A : ArithmeticModel)
def localBoxDefect (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.placeImage ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.placeImage ℓ (y.step a ⊓ z.step (c - a)))).toReal
def localHeight (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.heightAt (A.placeImage ℓ S) n.pt.1
def localHeightDefect (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.localDefect ℓ t S - A.localHeight ℓ S n + A.localHeight ℓ (kernelOnSubspace t S) n + A.localHeight ℓ (integerMatrixImage t S) n
structure LocalPointData (A : ArithmeticModel) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  relativeVolume_eq_zero : ∀ ℓ, (A.pl ℓ).relativeVolume (n ℓ) = 0
def localValuationPairing (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z))
def globalValuationPairing (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.localValuationPairing ℓ u y z
structure IntegralSupportData (A : ArithmeticModel) (k : ℕ) extends LocalModels.Data2 A.M k where
  integralMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intMatrixCast ℚ (integralMatrices v)
  one : ∀ v, (integralMatrices v).det = 1
  fin : ∀ v, A.isFiniteBasic (z v)
  H : ℕ
  bound : ∀ v, matrixHeight (integralMatrices v) ≤ H
variable {A}
def IntegralSupportData.u {k} (E : IntegralSupportData A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.integralMatrices v 0 0 * p.1 + E.integralMatrices v 0 1 * p.2
def IntegralSupportData.IsReduction {k} (E : IntegralSupportData A k) (P : Nat.Primes) (E' : LocalModels.Data2 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = intMatrixCast _ (E.integralMatrices v)) ∧ (∀ v, E'.z v = A.reduceFiltration P (E.z v)) ∧ E'.R = E.R
def LocalPointData.triv (A : ArithmeticModel) : LocalPointData A := ⟨∅, fun ℓ => (A.pl ℓ).centeredLift 0, fun ℓ => ((A.pl ℓ).centeredLift_bounds 0 0).2.1⟩
end ArithmeticModel

namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def volume3 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (kernelOnSubspace t S) - d.deg (ArithmeticModel.integerMatrixImage t S) + A.tau2 t S
def rationalVolume (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.volume3 S (clearDenominators t) - FiniteRankModel.relativeDimension (M := A.M) (S.map t) * Real.log (denominatorProduct t)
def restrictedVolume (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.rationalVolume (S₀ ⊓ S.comap2 t) t
def _root_.AuxiliaryTheory.ArithmeticModel.stepTensor (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  LocalModels.productSub fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.AuxiliaryTheory.laurentEvaluation (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def laurentVolumeCorrection (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step i) -
    FiniteRankModel.relativeDimension (y.step i) * (z.firstMoment * Real.log |(x : ℝ)|))
def adjustedSubspaceDegree (ν : LocalPointData A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.localHeight ℓ S (ν.n ℓ)
def adjustedFiltrationDegree (ν : LocalPointData A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def boxDegreeDefect (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localBoxDefect ℓ y z

variable (C : ℝ)

def DiscretizationBound : Prop := ∀ (x : PartitionPath CoordSlot) δ θ (h : 0 < δ) (a : ℝ≥0), x.IsFinitelyAdapted →
  A.isFiniteBasic (((A.F x).discretize δ θ h).truncate2 a) ∧ d.D (((A.F x).discretize δ θ h).truncate2 a) ≤ C * (norm2 (A.F x) + δ)

def BoxDefectLowerBound : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → GridBounded y δ R → GridBounded z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.boxDegreeDefect y z

def DisjointBlockDegreeBound : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset CoordSlot) (g : finiteRenamingGroup CoordSlot) (ν : LocalPointData A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ classPreservingRenamings (agreeOn (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) IntegrableChain.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R → -d.adjustedFiltrationDegree ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm2 y.centerByFirstMoment + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def EvaluationDegreeBound : Prop := ∀ {k} (E : IntegralSupportData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.IsAdapted (intPairToRat p) →
  d.D (E.eval2 (intPairToRat p)) ≤ ∑ v, d.D (E.z v) + E.totalRadius ^ 2 * ht p + C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius)

def _root_.AuxiliaryTheory.evaluationError (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def LocalEvaluationBounds : Prop :=
  ∀ {k} (E : IntegralSupportData A k) (R : ℕ) (p : ℤ × ℤ) (ν : LocalPointData A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.IsAdapted (intPairToRat p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment ^ 2 - ∑ v, d.adjustedFiltrationDegree ν (E.z v) - evaluationError C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.globalValuationPairing (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) - d.adjustedFiltrationDegree ν (E.eval2 (intPairToRat p))) ∧
    (∀ v, A.globalValuationPairing (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      ht p * norm2 (E.z v).centerByFirstMoment * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment + evaluationError C k R E.H) ∧
    ∀ v₀, E.integralMatrices v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment ^ 2 - ∑ v, d.adjustedFiltrationDegree ν (E.z v) - evaluationError C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.globalValuationPairing (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
        d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.adjustedFiltrationDegree ν (E.eval2 (intPairToRat p))

def GoodReductionBound : Prop := ∀ {k} (E : IntegralSupportData A k), ∃ reductionDefect : Nat.Primes → ℝ, (∀ P, 0 ≤ reductionDefect P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, reductionDefect P * Real.log P ≤
    2 * E.totalRadius * (∑ v, d.D (E.z v) + C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius))) ∧
  ∀ P (E' : LocalModels.Data2 (A.res P).M k), E.IsReduction P E' →
    (∀ (p : ℚ × ℚ) (p' : algClosureZMod P × algClosureZMod P), p ≠ 0 → p' ≠ 0 →
      norm2 ((E'.h (A.res P).mass).eval2 p') ^ 2 = norm2 ((E.h A.mass).eval2 p) ^ 2 + 2 * reductionDefect P) ∧
    ∀ p : ℤ × ℤ, E'.IsAdapted (p.1, p.2) →
      dist (A.reduceFiltration P (E.eval2 (intPairToRat p))) (E'.eval2 (p.1, p.2)) ^ 2 ≤ 4 * E.totalRadius * reductionDefect P

def nodeErrorBound {k} (E : IntegralSupportData A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.totalRadius + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.totalRadius + 1) ^ 2 * (Real.log (2 * E.H * (E.totalRadius + 1)) + ht p))

def NodeEvaluationBound : Prop := ∀ {k} (E : IntegralSupportData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.isFiniteBasic ((E.h A.mass).eval2 (intPairToRat p)) ∧ d.D ((E.h A.mass).eval2 (intPairToRat p)) ≤ d.nodeErrorBound C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeErrorBound C E p) ∧
    ∀ P (E' : LocalModels.Data2 (A.res P).M k), E.IsReduction P E' →
      dist (A.reduceFiltration P ((E.h A.mass).eval2 (intPairToRat p))) ((E'.h (A.res P).mass).eval2 (p.1, p.2)) ^ 2 ≤ 4 * E.totalRadius * err P

def ValuationPairingLowerBound : Prop := ∀ {k} (E : IntegralSupportData A k), E.IsAdapted (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.IsAdapted (u, 1) → A.isFiniteBasic z' → LocalModels.IsIntegerStep z' R' →
    padicValInt ℓ u * ((E.h A.mass).truncatedLocalPairing 1 z' R' - z'.firstMoment * ∑ v, (E.z v).firstMoment) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.eval2 (u, 1)) ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z'))

def FourPointAbcBound : Prop :=
  ∀ (a b c : ℕ) (E : LocalModels.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : LocalPointData A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.isFiniteBasic (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.adjustedFiltrationDegree ν (E.z 3) + A.globalValuationPairing a (E.z 3) (E.z 0) + A.globalValuationPairing b (E.z 3) (E.z 1) + A.globalValuationPairing c (E.z 3) (E.z 2) +
        d.laurentVolumeCorrection (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * norm2 (E.z 3).centerByFirstMoment * norm2 (E.eval2 (1, -1)).centerByFirstMoment + 9 * R₁ ^ 2 * Real.log c +
        (d.adjustedFiltrationDegree ν (E.z 0) + d.adjustedFiltrationDegree ν (E.z 1) + d.adjustedFiltrationDegree ν (E.z 2)) - d.adjustedFiltrationDegree ν (E.eval2 (1, -1)) +
        C * E.totalRadius ^ 3 * Real.log (2 * E.totalRadius)

structure DegreeEstimates : Prop where
  nonneg : 0 ≤ C
  discretization : d.DiscretizationBound C
  box : d.BoxDefectLowerBound C
  disjointBlock : d.DisjointBlockDegreeBound C
  evaluationDegree : d.EvaluationDegreeBound C
  localEvaluation : d.LocalEvaluationBounds C
  goodReduction : d.GoodReductionBound C
  node : d.NodeEvaluationBound C
  valuationPairing : d.ValuationPairingLowerBound C
  fourPointAbc : d.FourPointAbcBound C

def _root_.AuxiliaryTheory.ArithmeticModel.UniformlyBounded (A : ArithmeticModel) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.isFiniteBasic (y J) ∧ LocalModels.IsIntegerStep (y J) (c * lam J)

structure ConeLimitData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  v : FiltrationPlace 𝔏
  cls : (ℕ → A.M.F) → Filtration2 𝔏
  mv : (ℕ → finiteRenamingGroup CoordSlot) →* (v.T.toMeasuredLattice.X ≃ᵢ v.T.toMeasuredLattice.X)
  map_mem_base : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  volumeCompat : ∀ g n, v.relativeVolume (mv g n) = v.relativeVolume n
  map_origin : ∀ g, mv g IntegrableChain.o = IntegrableChain.o
  tendsto_scaled_inner2 : ∀ c y z, A.UniformlyBounded lam c y → A.UniformlyBounded lam c z →
    Tendsto (fun J => pairing2 (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (pairing2 (cls y) (cls z)))
  tendsto_scaled_degree : ∀ c y, A.UniformlyBounded lam c y → Tendsto (fun J => (y J).firstMoment / lam J) 𝒰 (𝓝 (cls y).firstMoment)
  scaled_ultralimit_add : ∀ c y z, A.UniformlyBounded lam c y → A.UniformlyBounded lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  tendsto_scaled_dist_smul : ∀ c y z (ξ : ℝ≥0), A.UniformlyBounded lam c y → A.UniformlyBounded lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  nu_action : ∀ c y (g : ℕ → finiteRenamingGroup CoordSlot), A.UniformlyBounded lam c y →
    v.centeredLift (cls fun J => A.toEquivariantModel.actOn (g J) (y J)) = mv g (v.centeredLift (cls y))
  pairing_action_invariant : ∀ c y (g : ℕ → finiteRenamingGroup CoordSlot) n, A.UniformlyBounded lam c y →
    v.b (cls fun J => A.toEquivariantModel.actOn (g J) (y J)) (mv g n) = v.b (cls y) n
  logLimit : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.isFiniteBasic (y J) ∧ A.isFiniteBasic (z J) ∧ LocalModels.IsIntegerStep (y J) (R' J) ∧ LocalModels.IsIntegerStep (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.laurentVolumeCorrection (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.centeredLift (ξ • cls z))))
  kappaBound : ∀ c y z (κ : ℝ), A.UniformlyBounded lam c y → A.UniformlyBounded lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.relativeVolume n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] ConeLimitData.rk

end DegreeTheory
end AuxiliaryTheory
