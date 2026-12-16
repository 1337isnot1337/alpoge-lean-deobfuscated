/- Reading edition
Define fiberInterpInt by mapping the integer nodes and query into a field of
characteristic p. If nodes coincide in the field, choose one input value at that
point. Use these interpolations with linear combinations and geodesics in the tower.
-/

module

public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
public import P.PrimeCoordinates.E.EquivariantWeightCutsAndProjections
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

section PerfectField2
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
def fiberInterpInt {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  supportFiberLimit p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K)
end PerfectField2

def sampleDegrees : Fin 3 → ℕ := ![0, 2, 3]
def upperLevel (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def upperScaleNN (η l : ℝ) : ℝ≥0 := (upperWindow η l).toNNReal
def lowerScaleNN (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def linearCombo {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) (s : ℤ) : SampleDomain → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def geodesicPoint {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure TowerConstants2 (W : ResidueClosureModel p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  q : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  f : ℕ → (SampleDomain → ZMod (p ^ n)) → W.M.F
  generator_zero_level : ∀ E, Uniform2 E → G 0 E = 0
  G_equivariant : ∀ j ≤ n, EquivariantPolarFamily (G j)
  G_box_add_eq : ∀ j ≤ n, Le (G j) (G j)
  G_neg_eq : ∀ j ≤ n, ∀ E, Uniform2 E → G j (fun ω => -E ω) = G j E
  G_eq_of_congr : ∀ j ≤ n, ∀ E E', Uniform2 E → Uniform2 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  G_le_partition : ∀ j ≤ n, Le (G j) (partitionValue W)
  G_norm_sq_and_gaussian_moments : ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (G j E) ^ 2 = j * windowLogWidth η ∧ HasGaussianEvenMomentBounds (G j E)
  equivariant_polar_family_of_weights : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, EquivariantPolarFamily fun E => geodesicPoint α (G j E) (G (j + 1) E)
  weighted_family_le_of_le : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => geodesicPoint α (G j E) (G (j + 1) E)) (partitionValue W)
  growth_geodesic_moments_and_bounds : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, Uniform2 E → HasGaussianEvenMomentBounds (geodesicPoint α (G j E) (G (j + 1) E)) ∧
    norm2 (geodesicPoint α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * windowLogWidth η ∧
    dist (geodesicPoint α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowLogWidth η
  q_equivariant : ∀ j < n, EquivariantPolarFamily (q j)
  q_le_scaled_partition : ∀ j < n, Le (q j) fun E => upperScaleNN η lam • partitionValue W E
  q_norm_le : ∀ j < n, ∀ E, Uniform2 E → norm2 (q j E) ≤ 2 * lam * √(n + 1)
  f_equivariant : ∀ j < n, EquivariantPolarFamily (f j)
  f_le_partition : ∀ j < n, Le (f j) (partitionValue W)
  f_norm_sq_eq : ∀ j < n, ∀ E, Uniform2 E → norm2 (f j E) ^ 2 = Real.log p + j * windowLogWidth η
  q_join_G_gaussian_moments : ∀ j < n, ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) → HasGaussianEvenMomentBounds (q j E₁ ⊞₂ upperScaleNN η lam • G j E₂)
  box_line_eq_of_sub_dvd_by_prime2 : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), Uniform2 (pair2 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η lam • G j E₂ = q j (linearCombo E₁ E₂ s') ⊞₂ upperScaleNN η lam • G j E₂
  three_sample_row_interpolation : ∀ j < n, ∀ (r : (SampleDomain → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ lam.toNNReal • G j E₂
    let u := fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) x 6
    InFixedPolar u ∧ cut2 W (upperLevel η lam) u = q j (linearCombo E₁ E₂ 6) ⊞₂ upperScaleNN η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : SampleDomain → Δ) (y : Fin 3 → W.M.F), Indep (pair2 E₁ E₂) Z → (∀ v, Invariant2 Z (y v)) →
      fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) y 6
  scaled_q_bounds : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, Uniform2 E → InFixedPolar (projectedShift W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (projectedShift W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  stabilizerProj_eq_smul_f : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', Uniform2 (pair2 E E') →
    stabilizerProj E (lam.toNNReal • partitionValue W (linearCombo E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  row_interpolation_of_alpha_lower : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (windowLogWidth η) / k ≤ α → α ≤ 1 → Uniform2 (pair2 E₁ E₂) →
    let x := fun v : Fin k => lowerScaleNN η lam • (geodesicPoint α (G j (linearCombo E₁ E₂ (c v))) (G (j + 1) (linearCombo E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (fiberInterpInt p c x s) ^ 2 ≤ 2 * k * lo η lam * (upperWindow η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * lowerScaleNN η lam)⁻¹ • fiberInterpInt p c x s)
      (geodesicPoint (α - 1 / k) (G j (linearCombo E₁ E₂ s)) (G (j + 1) (linearCombo E₁ E₂ s)) ⊞₂ geodesicPoint (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * windowLogWidth η) / k
  q_row_interpolation_dist_le : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → Uniform2 (pair2 E₁ E₂) →
    dist (fiberInterpInt p c (fun v => q j (linearCombo E₁ E₂ (c v)) ⊞₂ upperScaleNN η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η lam • G j E₂)) ≤ 7 * lam * √(windowLogWidth η)

def TowerConstants2.interpolated {W : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ) (E : SampleDomain → ZMod (p ^ n)) :
    W.M.F := geodesicPoint α (T.G j E) (T.G (j + 1) E)

structure TowerTransport (target3 : ResidueClosureModel p) (n : ℕ) (lam η : ℝ) where
  W : ResidueClosureModel p
  [dense : W.IsDense]
  φ : W.M.toSubmoduleModel.Hom target3.M.toSubmoduleModel
  size2 : ∀ S : W.M.Sub Unit, FiniteRankModel.relativeDimension (M := target3.M) (φ.app Unit S) = FiniteRankModel.relativeDimension S
  pushforward_action : ∀ (g : RenamingGroup) (y : W.M.F), FiniteRankModel.mapFiltration φ size2 (g • y) = g • FiniteRankModel.mapFiltration φ size2 y
  pushforward_path : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ size2 (W.F x) = target3.F x
  T : TowerConstants2 W n lam η
attribute [instance] TowerTransport.dense
def TowerTransport.pushforward {target3 : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (S : TowerTransport target3 n lam η) (y : S.W.M.F) : target3.M.F := FiniteRankModel.mapFiltration S.φ S.size2 y

end AuxiliaryTheory.PrimeCoordinates
