/- Reading edition
Defines integer-node fibre interpolation, geodesic points, tower constant data with step
axioms, and imported height transfer sites carrying a dimension-preserving equivariant map
between ambient structures.
-/

module

public import P.AuxiliaryBounds.C.CombinationSystemStructure
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (HasGaussianMoments cut2 meet2 stabilizerProj)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

section CharPSection
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def hDataZ {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  supportFiberLimit p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end CharPSection

def interpolationNodes : Fin 3 → ℕ := ![0, 2, 3]
def cutScale (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def hiNNReal (η l : ℝ) : ℝ≥0 := (hi2 η l).toNNReal
def loNNReal (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def scaledCombination {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) (s : ℤ) : SampleDomain → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def convexCombination {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure TowerConstants2 (W : ResidueClosureModel p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  q : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  f : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  zero_on_nondegenerate : ∀ E, Uniform2 E → G 0 E = 0
  equivariantG : ∀ j ≤ n, EquivariantPolarFamily (G j)
  leSelf : ∀ j ≤ n, Le (G j) (G j)
  neg_invariant : ∀ j ≤ n, ∀ E, Uniform2 E → G j (fun ω => -E ω) = G j E
  dvd_congr : ∀ j ≤ n, ∀ E E', Uniform2 E → Uniform2 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  lePartition : ∀ j ≤ n, Le (G j) (partitionValue W)
  norm_sq_spec : ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (G j E) ^ 2 = j * logWindowWidth η ∧ HasGaussianMoments (G j E)
  equivariant_polar_family_of_weights : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, EquivariantPolarFamily fun E => convexCombination α (G j E) (G (j + 1) E)
  interp_le_partition : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => convexCombination α (G j E) (G (j + 1) E)) (partitionValue W)
  interp_gaussian : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, Uniform2 E → HasGaussianMoments (convexCombination α (G j E) (G (j + 1) E)) ∧
    norm2 (convexCombination α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * logWindowWidth η ∧
    dist (convexCombination α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * logWindowWidth η
  equivariantQ : ∀ j < n, EquivariantPolarFamily (q j)
  leScaled : ∀ j < n, Le (q j) fun E => hiNNReal η lam • partitionValue W E
  hNormBound38 : ∀ j < n, ∀ E, Uniform2 E → norm2 (q j E) ≤ 2 * lam * √(n + 1)
  equivariantF : ∀ j < n, EquivariantPolarFamily (f j)
  bounded9 : ∀ j < n, Le (f j) (partitionValue W)
  norm_f_sq : ∀ j < n, ∀ E, Uniform2 E → norm2 (f j E) ^ 2 = Real.log p + j * logWindowWidth η
  gaussian_sum : ∀ j < n, ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) → HasGaussianMoments (q j E₁ ⊞₂ hiNNReal η lam • G j E₂)
  congr_of_dvd : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), Uniform2 (pair2 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (scaledCombination E₁ E₂ s) ⊞₂ hiNNReal η lam • G j E₂ = q j (scaledCombination E₁ E₂ s') ⊞₂ hiNNReal η lam • G j E₂
  split3 : ∀ j < n, ∀ (r : (SampleDomain → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ lam.toNNReal • G j E₂
    let u := hDataZ p (fun v => (interpolationNodes v : ℤ)) x 6
    InFixedPolar u ∧ cut2 W (cutScale η lam) u = q j (scaledCombination E₁ E₂ 6) ⊞₂ hiNNReal η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : SampleDomain → Δ) (y : Fin 3 → W.M.F), Indep (pair2 E₁ E₂) Z → (∀ v, Invariant2 Z (y v)) →
      hDataZ p (fun v => (interpolationNodes v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hDataZ p (fun v => (interpolationNodes v : ℤ)) y 6
  polar_scaled : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, Uniform2 E →
    InFixedPolar (meet2 W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (meet2 W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  scaled_compat : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', Uniform2 (pair2 E E') →
    stabilizerProj E (lam.toNNReal • partitionValue W (scaledCombination E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  injective_bound : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (logWindowWidth η) / k ≤ α → α ≤ 1 →
    Uniform2 (pair2 E₁ E₂) →
    let x := fun v : Fin k =>
      loNNReal η lam • (convexCombination α (G j (scaledCombination E₁ E₂ (c v))) (G (j + 1) (scaledCombination E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (hDataZ p c x s) ^ 2 ≤ 2 * k * lo η lam * (hi2 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • hDataZ p c x s)
      (convexCombination (α - 1 / k) (G j (scaledCombination E₁ E₂ s)) (G (j + 1) (scaledCombination E₁ E₂ s)) ⊞₂
        convexCombination (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * logWindowWidth η) / k
  injective_gaussian : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → Uniform2 (pair2 E₁ E₂) →
    dist (hDataZ p c (fun v => q j (scaledCombination E₁ E₂ (c v)) ⊞₂ hiNNReal η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (scaledCombination E₁ E₂ s) ⊞₂ hiNNReal η lam • G j E₂)) ≤ 7 * lam * √(logWindowWidth η)

def TowerConstants2.interpolateGenerators {W : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ)
    (E : SampleDomain → ZMod (p ^ n)) : W.M.F := convexCombination α (T.G j E) (T.G (j + 1) E)

structure DenseTowerRealization (ambient : ResidueClosureModel p) (n : ℕ) (lam η : ℝ) where
  W : ResidueClosureModel p
  [dense : W.IsDense]
  φ : W.M.toSubmoduleModel.Hom ambient.M.toSubmoduleModel
  size2 : ∀ S : W.M.Sub Unit, FiniteRankModel.size2 (M := ambient.M) (φ.app Unit S) = FiniteRankModel.size2 S
  shift_increment_renaming_smul2 : ∀ (g : RenamingGroup) (y : W.M.F), FiniteRankModel.mapFiltration φ size2 (g • y) = g • FiniteRankModel.mapFiltration φ size2 y
  transfer_eq : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ size2 (W.F x) = ambient.F x
  T : TowerConstants2 W n lam η
attribute [instance] DenseTowerRealization.dense
def DenseTowerRealization.shiftIncrement {ambient : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (S : DenseTowerRealization ambient n lam η) (y : S.W.M.F) : ambient.M.F :=
  FiniteRankModel.mapFiltration S.φ S.size2 y

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
