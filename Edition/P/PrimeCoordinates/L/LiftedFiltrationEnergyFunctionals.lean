/- Reading edition
Defines bounded and discrete-step filtrations and a lattice with evaluations, a
lower semicontinuous degree and local lifts. Introduces penalized energy and
correlation, minimizers with a quadratic energy gap, and bounded fibers.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportJ

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

def IsBoundedBy {L : Type*} [CompleteValuedLattice L] (z : Filtration2 L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def IsDiscreteBounded {L : Type*} [CompleteValuedLattice L] (z : Filtration2 L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ IsBoundedBy z R

variable {K : Type} [Field K] [Infinite K]

structure EvaluationTransfer (M : FiniteRankModel.{0} K) (hM : M.mass2 = 1) where
  S : Type
  [rk : CompleteValuedLattice S]
  massOne : mass2 S = 1
  ev : K → S →o M.Sub Unit
  val_apply2 : ∀ s x, val (ev s x) = val x
  evalTop : ∀ s, ev s ⊤ = ⊤
  constantLift : BoundedLatticeHom (M.Sub Unit) S
  evalConstantLift : ∀ s U, ev s (constantLift U) = U
  dg : S → ℝ≥0∞
  dg_constantLift_eq_zero : ∀ U, dg (constantLift U) = 0
  dg_le_of_tendsto : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => ValuedLattice.dist2 (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.relativeDimension (M := M) (φ.app ι A) = FiniteRankModel.relativeDimension A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : LocalModels.Data2 M k), ∃ h : Filtration2 S,
    (∀ s a, ev s (h.step a) = ((D.h hM).eval2 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).degree4 ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = Filtration2.indicator2 (U v)) →
      (∀ v, D.g v = LocalModels.chartMatrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ pairing2 (Filtration2.indicator2 x) h
attribute [instance] EvaluationTransfer.rk

namespace EvaluationTransfer
variable {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)
def evalAt (s : K) (ξ : Filtration2 L.S) : M.F := Filtration2.map2 (L.ev s) (L.val_apply2 s) (L.evalTop s) ξ
def totalDegree2 (ξ : Filtration2 L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem val_map_submodule (U : M.Sub Unit) : val (L.constantLift U) = val U := by rw [← L.val_apply2 0, L.evalConstantLift]
def constantFiltration (x : M.F) : Filtration2 L.S :=
  Filtration2.map2 (⟨L.constantLift, OrderHomClass.mono L.constantLift⟩ : M.Sub Unit →o L.S) L.val_map_submodule L.constantLift.map_top' x
variable {ι : Type} [Fintype ι]
def penalizedEnergy (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Filtration2 L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evalAt (ν i) ξ) ^ 2) / 2 + ϑ * (L.totalDegree2 ξ).toReal
def penalizedCorrelation (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Filtration2 L.S) : ℝ :=
  (𝔼 i, pairing2 (z i) (L.evalAt (ν i) ξ)) - ϑ * (L.totalDegree2 ξ).toReal
def IsQuadraticGrowthMinimizer (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Filtration2 L.S) : Prop :=
  L.totalDegree2 ξ ≠ ∞ ∧ ∀ ζ, L.totalDegree2 ζ ≠ ∞ → L.penalizedEnergy ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.penalizedEnergy ν ϑ z ζ
end EvaluationTransfer

open Classical in
def HasBoundedFibers {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end AuxiliaryTheory.PrimeCoordinates
