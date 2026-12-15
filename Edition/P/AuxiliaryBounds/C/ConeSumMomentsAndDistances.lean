/- Reading edition
Transfers finite cone sums through the core map and establishes vanishing first moments,
bounds for norms and even moments, coordinate invariance and a squared distance formula.
-/

module
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.C.ConeMomentBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem shift_increment_finset_box_sum2 {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  induction s.toList with
  | nil => simp [c.shift_increment_zero2]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.shift_increment_box, ih]

namespace Setup2
variable (w : Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem cone_sum_eq_core_shift_increment (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P hP) n a fun o α => E α o) := by
  unfold Setup2.coneSum2 Cone.coneSum2
  rw [shift_increment_finset_box_sum2]
  congr 1
  funext α
  simp only [Setup2.cone2, dif_pos hP]

theorem cone_sum_first_moment_zero {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) : (w.coneSum2 P n a E).mean2 = 0 := by
  rw [cone_sum_eq_core_shift_increment w P hP, ((w.core P).pushforward_law_and_first_moment _).2]
  exact InFixedPolar.mean2 ((Cone.cone_sum_equivariant_polar (w.sys P hP) ha).outputNode _ hE)

theorem norm_cone_sum_le {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) :
    norm2 (w.coneSum2 P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [cone_sum_eq_core_shift_increment w P hP, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
  exact Cone.norm_cone_sum_le (w.sys P hP) ha h hE

theorem cone_sum_even_moment_bound {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.coneSum2 P n a E).extendedGroupLaw ∧
      ∫ t, t ^ (2 * k) ∂(w.coneSum2 P n a E).extendedGroupLaw ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm2 (w.coneSum2 P n a E) ^ (2 * k) := by
  rw [cone_sum_eq_core_shift_increment w P hP, ((w.core P).pushforward_law_and_first_moment _).1, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
  exact Cone.gaussian_moment_bound2 (w.sys P hP) ha hE k

theorem cone_update_eq2 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.coneSum2 P n a E := by
  rw [cone_sum_eq_core_shift_increment w P hP, cone_sum_eq_core_shift_increment w P hP, ← Cone.cone_update_eq2 (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem dist_sq_cone_sum_eq_block_sum {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (hb : ∀ α, IsDecreasingProfile n (b α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    dist (w.coneSum2 P n a E) (w.coneSum2 P n b E) ^ 2 = ∑ α, Cone.logDistanceSq2 (P : ℕ) n (a α) (b α) := by
  rw [cone_sum_eq_core_shift_increment w P hP, cone_sum_eq_core_shift_increment w P hP, (w.core P).isometry_shift_increment.dist_eq]
  exact Cone.dist_sq_cone_sum_eq_block_sum (w.sys P hP) ha hb hE
end Setup2

end ZeroEstimates
