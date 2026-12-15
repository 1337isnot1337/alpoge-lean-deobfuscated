/- Reading edition
Defines convex mixtures (1−α)x ⊞ αy of level functions and shows that mixing commutes with
lifting to higher levels while preserving equivariance, order bounds and the Gram pairing
(j + αα′)·log ratio.
-/

module

public import P.AuxiliaryBounds.L.LiftStepsAndOrderedLevelTower

import P.AuxiliaryBounds.L.LevelReductionAndLifting

import P.AuxiliaryBounds.W.WindowIndicatorLiftInterpolation

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (projected_shift_equivariant)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def mixRows {n : ℕ} (x y : DigitFamily W n) (α : ℝ≥0) : DigitFamily W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev DigitFamily.mul {n : ℕ} (c : ℝ≥0) (x : DigitFamily W n) : DigitFamily W n := fun E => c • x E

structure WindowTower (D : WeightedSupportData W) (n : ℕ) (η l : ℝ) where
  G : ℕ → DigitFamily W n
  f : ℕ → DigitFamily W n
  q : ℕ → DigitFamily W n
  level_zero_eq_zero : ∀ E, G 0 E = 0
  equivariant_polar_family_level : ∀ j ≤ n, EquivariantPolarFamily (G j)
  congr_mod : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  level_unit_mul : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → G j (fun ω => β * E ω) = G j E
  level_mono_weight_and_index : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  level_le_smul_partition_element : ∀ j ≤ n, Le (G j) (partitionValue W)
  gram_partition_element_level : ∀ j ≤ n, ∀ E, Uniform2 E → pairing2 (partitionValue W E) (G j E) = j * logWindowWidth η ∧ norm2 (G j E) ^ 2 = j * logWindowWidth η
  controlled_approx_level_low_digit_sum : ∀ j ≤ n, ∀ E, Uniform2 E →
    ControlledApprox (prefixPartitionSum W n E) (G j E) (digitWeightedSum D n (fun i => if i < j then windowWeight η l else 0) E)
  G_shift : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  equivariant_polar_family_prepend_digit : ∀ j < n, EquivariantPolarFamily (f j)
  prepend_digit_le_partition_element : ∀ j < n, Le (f j) (partitionValue W)
  norm_f_sq : ∀ j < n, ∀ E, Uniform2 E → norm2 (f j E) ^ 2 = Real.log p + j * logWindowWidth η
  fCongrModPow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  prepend_digit_le_self : ∀ j < n, Le (f j) (f j)
  prepend_digit_box_up_add_prime_mul : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  gSuccLeF : ∀ j < n, Le (G (j + 1)) (f j)
  q_good : ∀ j < n, EquivariantPolarFamily (q j)
  qCongrModPow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  qUnitInvariant : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → q j (fun ω => β * E ω) = q j E
  qLeSelf : ∀ j < n, Le (q j) (q j)
  q_le2 : ∀ j < n, Le (q j) fun E => upperThreshold η l • partitionValue W E
  norm_q_le : ∀ j < n, ∀ E, Uniform2 E → norm2 (q j E) ≤ 2 * l * √(n + 1)
  q_shift : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ upperThreshold η l • G j L' = q j L ⊞₂ upperThreshold η l • G j L'
  mix_rows_up_polar_and_bounds : ∀ j < n, ∀ α ≤ 1, EquivariantPolarFamily (mixRows (G j) (G (j + 1)) α) ∧ Le (mixRows (G j) (G (j + 1)) α) (partitionValue W) ∧
    Le (G j) (mixRows (G j) (G (j + 1)) α)
  gram_mix_rows_up : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, Uniform2 E →
    pairing2 (mixRows (G j) (G (j + 1)) α E) (mixRows (G j) (G (j + 1)) α' E) = (j + α * α') * logWindowWidth η
  mix_rows_up_prime_shift_invariant : ∀ j < n, ∀ α ≤ 1, ∀ L L', Uniform2 (pair2 L L') →
    mixRows (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = mixRows (G j) (G (j + 1)) α L ⊞₂ G j L'
  mix_rows_and_energy_up_gaussian_moments : ∀ j < n, ∀ α ≤ 1, ∀ E E', Uniform2 (pair2 E E') → HasGaussianMoments (mixRows (G j) (G (j + 1)) α E) ∧ HasGaussianMoments (q j E) ∧
    HasGaussianMoments (mixRows (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasGaussianMoments (q j E ⊞₂ upperThreshold η l • G j E')
  prepend_or_window_lift_pair : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    let X := component2 (DigitFamily.mul l.toNNReal x) (DigitFamily.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧
    cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) = component2 (q j) (DigitFamily.mul (upperThreshold η l) (G j)) E₁ E₂ (6 : ZMod p)
  meet_mul_up_polar_and_dist_sq_le : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → EquivariantPolarFamily (meet2 W l.toNNReal (DigitFamily.mul ρ (q j))) ∧ ∀ E, Uniform2 E →
    dist (meet2 W l.toNNReal (DigitFamily.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  monotone_bound : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E E') →
    stabilizerProj E (c • partitionValue W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  interpolation_of_exp_le_card_mul : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) →
    2 * Real.exp (logWindowWidth η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (hi2 η l - lo η l) +
      (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi2 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
      (component2 (mixRows (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (mixRows (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * logWindowWidth η) / C.card
  interpolation_of_three_le_card : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) → 3 ≤ C.card →
    let Φ := component2 (q j) (DigitFamily.mul (upperThreshold η l) (G j)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logWindowWidth η)

open FiniteBound in
private theorem OrderedLevels.up_le_up [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : Orthogonal2 p η l) (T : OrderedLevels D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact FiniteBound.up_le_up hn (T.good j).flat
  | succ i hji ih =>
    have hiLe : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := FiniteBound.up_le_up hn
      ((O.lift_up h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_up i.le_succ hn] at hle
    exact Le.trans (equivariant_polar_family_up (hji.trans hiLe) (T.good j).symmetric2).eqv (equivariant_polar_family_up hiLe (T.good i).symmetric2)
      (equivariant_polar_family_up hn (T.good (i + 1)).symmetric2).eqv (ih hiLe) hle

namespace FiniteBound

variable {j n : ℕ}

private theorem mix_rows_up_up (x y : DigitFamily W j) (α : ℝ≥0) : mixRows (x.up n) (y.up n) α = (mixRows x y α).up n := rfl

private theorem mul_up2 (c : ℝ≥0) (x : DigitFamily W j) : DigitFamily.mul c (x.up n) = (DigitFamily.mul c x).up n := rfl

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j} {O : GrowthLiftData D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
  (hj : j + 1 ≤ n) {G' q x : DigitFamily W (j + 1)} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

include h hG hj

private theorem lift_up_prime_shift_invariant {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_up j.le_succ hj G]
  exact up_prime_shift_invariant (y := DigitFamily.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem lift_up_has_gaussian_moments {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    HasGaussianMoments (x.up n E₁) ∧ HasGaussianMoments (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_up j.le_succ hj G]
  exact hx.mix_rows_and_energy_up_gaussian_moments h hG (O.lift_smul_up h hG ϱ) (nondegenerate_pair_reduce hj hj hE)

private theorem exists_lift_smul_window_mix_rows_up (hG' : O.Lift 1 (windowWeight η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowWeight η l) x ∧ mixRows (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, lift_smul_window_indicator_mix_rows h hG hG' hα, ?_⟩
  rw [← up_up j.le_succ hj G, mix_rows_up_up]
  rfl

variable (hG' : O.Lift 1 (windowWeight η l) G') (hq : O.Lift (upperThreshold η l) (energy η l) q)

section PrimePowerSteps

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem mix_rows_up_eq_up_succ_mix : mixRows (G.up n) (G'.up n) α =
    DigitFamily.up n (fun E : SampleDomain → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← up_up (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem mix_rows_up_polar_and_bounds : EquivariantPolarFamily (mixRows (G.up n) (G'.up n) α) ∧ Le (mixRows (G.up n) (G'.up n) α) (partitionValue W) ∧
    Le (G.up n) (mixRows (G.up n) (G'.up n) α) := by
  have L := lift_smul_window_indicator_mix_rows h hG hG' hα
  have hStep := GrowthLiftData.lift_smul_up h hG O 1
  rw [mix_rows_up_eq_up_succ_mix h hG hj]
  refine ⟨equivariant_polar_family_up hj L.symmetric2, up_le_partition_element hj L.symmetric2.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← up_up (Nat.le_succ j) hj G]
  refine up_le_up hj ?_
  have := hStep.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem gram_mix_rows_up (hα' : α' ≤ 1) (hE : Uniform2 E₁) :
    pairing2 (mixRows (G.up n) (G'.up n) α E₁) (mixRows (G.up n) (G'.up n) α' E₁) = (j + α * α') * logWindowWidth η := by
  rw [mix_rows_up_eq_up_succ_mix h hG hj, mix_rows_up_eq_up_succ_mix h hG hj]
  exact gram_mixed_rows h hG hG' hα hα' (nondegenerate_reduce_of_le hj hE)

private theorem mix_rows_up_prime_shift_invariant (hE : Uniform2 (pair2 E₁ E₂)) :
    mixRows (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := lift_smul_window_indicator_mix_rows h hG hG' hα
  have hx : ∀ L₁ L₂, Uniform2 (pair2 L₁ L₂) →
      (fun E : SampleDomain → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [mix_rows_up_eq_up_succ_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
  exact up_prime_shift_invariant hj hx hE

include hq in
private theorem mix_rows_and_energy_up_gaussian_moments (hE : Uniform2 (pair2 E₁ E₂)) : HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁) ∧ HasGaussianMoments (q.up n E₁) ∧
    HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ HasGaussianMoments (q.up n E₁ ⊞₂ upperThreshold η l • G.up n E₂) := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have A := (lift_smul_window_indicator_mix_rows h hG hG' hα).mix_rows_and_energy_up_gaussian_moments h hG (GrowthLiftData.lift_smul_up h hG O 1) hRenamed
  have B := hq.mix_rows_and_energy_up_gaussian_moments h hG (GrowthLiftData.lift_smul_up h hG O (upperThreshold η l)) hRenamed
  simp only [one_smul] at A
  rw [mix_rows_up_eq_up_succ_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem interpolation_of_exp_le_card_mul (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂))
    (hC : 2 * Real.exp (logWindowWidth η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (hi2 η l - lo η l) +
      (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi2 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (component2 (mixRows (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (mixRows (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * logWindowWidth η) / C.card := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have key := hG'.window_lift_of_card_mul_lower_bound h hG hRenamed C hα hC s
  let interpMap : ℝ≥0 → DigitFamily W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, component2 (mixRows (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      component2 (interpMap β) (G.up (j + 1)) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := fun β => by
    rw [mix_rows_up_eq_up_succ_mix h hG hj, ← up_up (Nat.le_succ j) hj G]
    exact shifted_step_up hj (interpMap β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, component2 (mixRows (G.up n) (G'.up n) β) (mixRows (G.up n) (G'.up n) γ) E₁ E₂ =
      component2 (interpMap β) (interpMap γ) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := fun β γ => by
    rw [mix_rows_up_eq_up_succ_mix h hG hj, mix_rows_up_eq_up_succ_mix h hG hj]
    exact shifted_step_up hj (interpMap β) (interpMap γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end PrimePowerSteps

include hq

include hG' in
private theorem prepend_or_window_lift_pair {x : DigitFamily W n} (hx : x = (prependDigit G).up n ∨ x = G'.up n) (hE : Uniform2 (pair2 E₁ E₂)) :
    let X := component2 (DigitFamily.mul l.toNNReal x) (DigitFamily.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧ cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) =
      component2 (q.up n) (DigitFamily.mul (upperThreshold η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = prependDigit G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := exists_measurable_superset_indicator_lift h hG hG' hx'
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have e : component2 (DigitFamily.mul l.toNNReal (x'.up n)) (DigitFamily.mul l.toNNReal (G.up n)) E₁ E₂ =
      component2 (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁)
        (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shifted_step_up hj (DigitFamily.mul l.toNNReal x') (DigitFamily.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : component2 (q.up n) (DigitFamily.mul (upperThreshold η l) (G.up n)) E₁ E₂ =
      component2 q (fun E => upperThreshold η l • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shifted_step_up hj q (DigitFamily.mul (upperThreshold η l) (G.up (j + 1))) E₁ E₂
  have hMain := fibre_interp_six_eq_energy_shifted_step h hG hq hS hA hL hRenamed
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s hLoc hy => hL.fibre_interp_shifted_step_box_of_indep h hG hRenamed C (hLoc.mono ?_ fun _ _ e => e) y hy s, hMain.1, hMain.2⟩
  intro ω ω' e
  simp only [pair2, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem meet_mul_up_polar_and_dist_sq_le {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (controlled_approx_of_same_point : ∀ L, Uniform2 L →
      dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    EquivariantPolarFamily (meet2 W l.toNNReal (DigitFamily.mul ρ (q.up n))) ∧ ∀ E, Uniform2 E →
      dist (meet2 W l.toNNReal (DigitFamily.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.lift_meet_smul_energy h hG hq hρ
  have hy : Eqv (DigitFamily.mul ρ (q.up n)) := (equivariant_polar_family_up hj (hq.smul h hG ρ).symmetric2).eqv
  have e : ∀ E, Uniform2 E → meet2 W l.toNNReal (DigitFamily.mul ρ (q.up n)) E =
      meet2 W l.toNNReal (fun E => ρ • q E) (reduce2 p (j + 1) ∘ E) := fun E hE =>
    meet_up hj (hq.smul h hG ρ).symmetric2.eqv _ hE
  refine ⟨⟨projected_shift_equivariant hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.symmetric2.outputNode _ (nondegenerate_reduce_of_le hj hE)
  · rw [e E hE]
    exact controlled_approx_of_same_point _ (nondegenerate_reduce_of_le hj hE)

private theorem interpolation_of_three_le_card (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := component2 (q.up n) (DigitFamily.mul (upperThreshold η l) (G.up n)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logWindowWidth η) := by
  have hRenamed := nondegenerate_pair_reduce hj hj hE
  have e2 : component2 (q.up n) (DigitFamily.mul (upperThreshold η l) (G.up n)) E₁ E₂ =
      component2 q (fun E => upperThreshold η l • G.up (j + 1) E) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← up_up (Nat.le_succ j) hj G]
    exact shifted_step_up hj q (DigitFamily.mul (upperThreshold η l) (G.up (j + 1))) E₁ E₂
  have key := hq.rho_prime_lift_of_three_le_card h hG hRenamed C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end FiniteBound

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
