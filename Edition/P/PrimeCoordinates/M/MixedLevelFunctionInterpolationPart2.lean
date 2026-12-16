/- Reading edition
Defines convex mixtures of level functions and an interval dimension model record. Shows
mixtures commute with lifting, keep equivariance and partition bounds, and satisfy Gram,
Gaussian moment and distance estimates.
-/

module

public import P.PrimeCoordinates.O.OrderedLevelLiftSequencePart2

import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2

import P.PrimeCoordinates.Z.ZilberPinkWindowLiftInterpolation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def mixRows {n : ℕ} (x y : LevelFunction W n) (α : ℝ≥0) : LevelFunction W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev LevelFunction.mul {n : ℕ} (c : ℝ≥0) (x : LevelFunction W n) : LevelFunction W n := fun E => c • x E

structure IntervalDimensionModel (D : WeightedSupportSystem W) (n : ℕ) (η l : ℝ) where
  G : ℕ → LevelFunction W n
  f : ℕ → LevelFunction W n
  q : ℕ → LevelFunction W n
  generator_zero_level : ∀ E, G 0 E = 0
  up_symmetric : ∀ j ≤ n, EquivariantPolarFamily (G j)
  G_eq_of_congr : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  generator_unit_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → G j (fun ω => β * E ω) = G j E
  generator_mono : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  generator_le_smul_partition : ∀ j ≤ n, Le (G j) (partitionValue W)
  gram_partition_generator : ∀ j ≤ n, ∀ E, Uniform2 E → pairing2 (partitionValue W E) (G j E) = j * dyadicScale η ∧ norm2 (G j E) ^ 2 = j * dyadicScale η
  generator_controlled_by_digit_sum : ∀ j ≤ n, ∀ E, Uniform2 E →
    ControlledApprox (prefixPartitionSum W n E) (G j E) (weighted_digit_sum_mem D n (fun i => if i < j then windowIndicator η l else 0) E)
  shiftByPMul : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  prepend_digit_symmetric : ∀ j < n, EquivariantPolarFamily (f j)
  prepend_digit_le_partition : ∀ j < n, Le (f j) (partitionValue W)
  f_norm_sq_eq : ∀ j < n, ∀ E, Uniform2 E → norm2 (f j E) ^ 2 = Real.log p + j * dyadicScale η
  fCongrModPow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  prepend_digit_flat : ∀ j < n, Le (f j) (f j)
  prepend_box_up_shear_invariant : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  gSuccLeF : ∀ j < n, Le (G (j + 1)) (f j)
  q_equivariant : ∀ j < n, EquivariantPolarFamily (q j)
  qCongrModPow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  qUnitInvariant : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → q j (fun ω => β * E ω) = q j E
  qLeSelf : ∀ j < n, Le (q j) (q j)
  q_le_integrated_column_dimension : ∀ j < n, Le (q j) fun E => upperThreshold η l • partitionValue W E
  q_norm_le : ∀ j < n, ∀ E, Uniform2 E → norm2 (q j E) ≤ 2 * l * √(n + 1)
  prime_shift_invariant : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ upperThreshold η l • G j L' = q j L ⊞₂ upperThreshold η l • G j L'
  mix_rows_admissible_and_bounds : ∀ j < n, ∀ α ≤ 1, EquivariantPolarFamily (mixRows (G j) (G (j + 1)) α) ∧ Le (mixRows (G j) (G (j + 1)) α) (partitionValue W) ∧
    Le (G j) (mixRows (G j) (G (j + 1)) α)
  gram_mix_rows : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, Uniform2 E →
    pairing2 (mixRows (G j) (G (j + 1)) α E) (mixRows (G j) (G (j + 1)) α' E) = (j + α * α') * dyadicScale η
  mix_rows_shift_add : ∀ j < n, ∀ α ≤ 1, ∀ L L', Uniform2 (pair2 L L') →
    mixRows (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = mixRows (G j) (G (j + 1)) α L ⊞₂ G j L'
  gaussian_moments_and_box : ∀ j < n, ∀ α ≤ 1, ∀ E E', Uniform2 (pair2 E E') → HasGaussianMoments (mixRows (G j) (G (j + 1)) α E) ∧ HasGaussianMoments (q j E) ∧
    HasGaussianMoments (mixRows (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasGaussianMoments (q j E ⊞₂ upperThreshold η l • G j E')
  endpoint_row_pair_estimate : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    let X := component2 (LevelFunction.mul l.toNNReal x) (LevelFunction.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧
    cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) = component2 (q j) (LevelFunction.mul (upperThreshold η l) (G j)) E₁ E₂ (6 : ZMod p)
  lift_projected_row_approximation : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → EquivariantPolarFamily (meet2 W l.toNNReal (LevelFunction.mul ρ (q j))) ∧ ∀ E, Uniform2 E →
    dist (meet2 W l.toNNReal (LevelFunction.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  stabilizerProj_eq_smul_prepend_up2 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E E') →
    stabilizerProj E (c • partitionValue W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  mix_rows_large_set_estimate : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) →
    2 * Real.exp (dyadicScale η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
      (component2 (mixRows (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (mixRows (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * dyadicScale η) / C.card
  three_point_set_estimate : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) → 3 ≤ C.card →
    let Φ := component2 (q j) (LevelFunction.mul (upperThreshold η l) (G j)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η)

open RowInterpolation in
private theorem OrderedLevels.le_up_of_le [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) (T : OrderedLevels D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact RowInterpolation.le_up_of_le hn (T.good j).flat
  | succ i hji ih =>
    have hiLe : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := RowInterpolation.le_up_of_le hn
      ((O.lift_up_zero h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_up i.le_succ hn] at hle
    exact Le.trans (symmetric_up2 (hji.trans hiLe) (T.good j).symmetric2).eqv (symmetric_up2 hiLe (T.good i).symmetric2)
      (symmetric_up2 hn (T.good (i + 1)).symmetric2).eqv (ih hiLe) hle

namespace RowInterpolation

variable {j n : ℕ}

private theorem mix_rows_up (x y : LevelFunction W j) (α : ℝ≥0) : mixRows (x.up n) (y.up n) α = (mixRows x y α).up n := rfl

private theorem mul_up (c : ℝ≥0) (x : LevelFunction W j) : LevelFunction.mul c (x.up n) = (LevelFunction.mul c x).up n := rfl

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} {O : GrowthActionCompatibility D η l G} (h : WindowParameterBounds p η l) (hG : Good D η l j G)
  (hj : j + 1 ≤ n) {G' q x : LevelFunction W (j + 1)} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

include h hG hj

private theorem lift_up_shift_add {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_up j.le_succ hj G]
  exact up_prime_shift_invariant (y := LevelFunction.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem lift_up_gaussian_moments {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    HasGaussianMoments (x.up n E₁) ∧ HasGaussianMoments (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_up j.le_succ hj G]
  exact hx.gaussian_moments_and_box h hG (O.lift_smul_up_zero h hG ϱ) (nondegenerate_pair_reduce hj hj hE)

private theorem exists_lift_mix_rows (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowIndicator η l) x ∧ mixRows (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, lift_mix_window h hG hG' hα, ?_⟩
  rw [← up_up j.le_succ hj G, mix_rows_up]
  rfl

variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (upperThreshold η l) (energy η l) q)

section PrimePowerSteps

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem mixRows_up_eq_up_mix : mixRows (G.up n) (G'.up n) α =
    LevelFunction.up n (fun E : SampleDomain → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← up_up (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem mix_rows_admissible_and_bounds : EquivariantPolarFamily (mixRows (G.up n) (G'.up n) α) ∧ Le (mixRows (G.up n) (G'.up n) α) (partitionValue W) ∧
    Le (G.up n) (mixRows (G.up n) (G'.up n) α) := by
  have L := lift_mix_window h hG hG' hα
  have hStep := GrowthActionCompatibility.lift_smul_up_zero h hG O 1
  rw [mixRows_up_eq_up_mix h hG hj]
  refine ⟨symmetric_up2 hj L.symmetric2, up_le_partition hj L.symmetric2.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← up_up (Nat.le_succ j) hj G]
  refine le_up_of_le hj ?_
  have := hStep.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem gram_mix_rows (hα' : α' ≤ 1) (hE : Uniform2 E₁) :
    pairing2 (mixRows (G.up n) (G'.up n) α E₁) (mixRows (G.up n) (G'.up n) α' E₁) = (j + α * α') * dyadicScale η := by
  rw [mixRows_up_eq_up_mix h hG hj, mixRows_up_eq_up_mix h hG hj]
  exact gram_weighted_combinations_eq h hG hG' hα hα' (nondegenerate_reduce hj hE)

private theorem mix_rows_shift_add (hE : Uniform2 (pair2 E₁ E₂)) :
    mixRows (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := lift_mix_window h hG hG' hα
  have hx : ∀ L₁ L₂, Uniform2 (pair2 L₁ L₂) →
      (fun E : SampleDomain → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [mixRows_up_eq_up_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
  exact up_prime_shift_invariant hj hx hE

include hq in
private theorem gaussian_moments_and_box (hE : Uniform2 (pair2 E₁ E₂)) : HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁) ∧ HasGaussianMoments (q.up n E₁) ∧
    HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ HasGaussianMoments (q.up n E₁ ⊞₂ upperThreshold η l • G.up n E₂) := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have A := (lift_mix_window h hG hG' hα).gaussian_moments_and_box h hG (GrowthActionCompatibility.lift_smul_up_zero h hG O 1) hRenamed
  have B := hq.gaussian_moments_and_box h hG (GrowthActionCompatibility.lift_smul_up_zero h hG O (upperThreshold η l)) hRenamed
  simp only [one_smul] at A
  rw [mixRows_up_eq_up_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem mix_rows_large_set_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂))
    (hC : 2 * Real.exp (dyadicScale η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (component2 (mixRows (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (mixRows (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * dyadicScale η) / C.card := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have key := hG'.lift_levelStep_bound h hG hRenamed C hα hC s
  let interpMap : ℝ≥0 → LevelFunction W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, component2 (mixRows (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      component2 (interpMap β) (G.up (j + 1)) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := fun β => by
    rw [mixRows_up_eq_up_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
    exact shiftedStep_up hj (interpMap β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, component2 (mixRows (G.up n) (G'.up n) β) (mixRows (G.up n) (G'.up n) γ) E₁ E₂ =
      component2 (interpMap β) (interpMap γ) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := fun β γ => by
    rw [mixRows_up_eq_up_mix h hG hj, mixRows_up_eq_up_mix h hG hj]
    exact shiftedStep_up hj (interpMap β) (interpMap γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end PrimePowerSteps

include hq

include hG' in
private theorem endpoint_row_pair_estimate {x : LevelFunction W n} (hx : x = (prependDigit G).up n ∨ x = G'.up n) (hE : Uniform2 (pair2 E₁ E₂)) :
    let X := component2 (LevelFunction.mul l.toNNReal x) (LevelFunction.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧ cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) =
      component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = prependDigit G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := exists_indicator_lift_of_scaled_row h hG hG' hx'
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have e : component2 (LevelFunction.mul l.toNNReal (x'.up n)) (LevelFunction.mul l.toNNReal (G.up n)) E₁ E₂ =
      component2 (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁)
        (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shiftedStep_up hj (LevelFunction.mul l.toNNReal x') (LevelFunction.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂ =
      component2 q (fun E => upperThreshold η l • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shiftedStep_up hj q (LevelFunction.mul (upperThreshold η l) (G.up (j + 1))) E₁ E₂
  have hMain := three_node_interp_polar_and_cut h hG hq hS hA hL hRenamed
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s hLoc hy => hL.fibreInterp_add_fixed h hG hRenamed C (hLoc.mono ?_ fun _ _ e => e) y hy s, hMain.1, hMain.2⟩
  intro ω ω' e
  simp only [pair2, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem lift_projected_row_approximation {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (controlled_approx_of_same_point : ∀ L, Uniform2 L →
      dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    EquivariantPolarFamily (meet2 W l.toNNReal (LevelFunction.mul ρ (q.up n))) ∧ ∀ E, Uniform2 E →
      dist (meet2 W l.toNNReal (LevelFunction.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.lift_scaled_energy h hG hq hρ
  have hy : Eqv (LevelFunction.mul ρ (q.up n)) := (symmetric_up2 hj (hq.smul h hG ρ).symmetric2).eqv
  have e : ∀ E, Uniform2 E → meet2 W l.toNNReal (LevelFunction.mul ρ (q.up n)) E =
      meet2 W l.toNNReal (fun E => ρ • q E) (reduce2 p (j + 1) ∘ E) := fun E hE =>
    scaled_operator_up hj (hq.smul h hG ρ).symmetric2.eqv _ hE
  refine ⟨⟨projected_shift_equivariant hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.symmetric2.outputNode _ (nondegenerate_reduce hj hE)
  · rw [e E hE]
    exact controlled_approx_of_same_point _ (nondegenerate_reduce hj hE)

private theorem three_point_set_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η) := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have e2 : component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂ =
      component2 q (fun E => upperThreshold η l • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shiftedStep_up hj q (LevelFunction.mul (upperThreshold η l) (G.up (j + 1))) E₁ E₂
  have key := hq.dist_fibreInterp_card_smul_le h hG hRenamed C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end RowInterpolation

end AuxiliaryTheory.PrimeCoordinates
