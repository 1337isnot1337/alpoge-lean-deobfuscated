/- Reading edition
Transfers cone combination identities through the core map to establish additivity,
nonnegative homogeneity, renaming equivariance, and decomposition over disjoint index
types.
-/

module
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.D.DigitSumApproximationAndEvenMoments
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem shiftIncrement_finsetBoxSum2 {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [c.pushforward_zero]
  | cons x l ih => simp [c.pushforward_add, ih]

private theorem finsetBoxSum_eq_zero_of_forall {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : coneSum s u = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace Setup2
variable (w : Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem conePoint_eq_core_shift (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P hP) n a fun o α => E α o) := by
  unfold Setup2.coneSum2 Cone.coneSum2
  rw [shiftIncrement_finsetBoxSum2]
  congr 1
  funext α
  simp [Setup2.cone2, hP]

theorem cone_add_eq_join {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (hb : ∀ α, IsDecreasingProfile n (b α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (a + b) E = w.coneSum2 P n a E ⊞₂ w.coneSum2 P n b E := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.cone_add_eq_join (w.sys P hP) ha hb hE,
    Core.pushforward_add]

theorem cone_sum_smul {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (t : ℝ≥0)
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (t • a) E = t • w.coneSum2 P n a E := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.cone_sum_smul (w.sys P hP) ha t hE, Core.pushforward_smul]

theorem conePoint_zero_profile {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [conePoint_eq_core_shift w P hP]
  have h0 : Cone.coneSum2 (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.coneSum2
    exact finsetBoxSum_eq_zero_of_forall _ fun α => Cone.layered_digit_sum_zero (w.sys P hP) ((nondegenerate_family_iff.1 hE).1 α)
  rw [h0, Core.pushforward_zero]

theorem smul_conePoint_eq_rename {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (g : RenamingGroup)
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    g • w.coneSum2 P n a E = w.coneSum2 P n a fun α => rename2 g (E α) := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, ← Core.pushforward_action]
  congr 1
  exact (Cone.cone_sum_equivariant_polar (w.sys P hP) ha).eqv g _ hE

theorem cone_sum_sum_type_split {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α))
    {E : σ ⊕ τ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n a E = w.coneSum2 P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.coneSum2 P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.cone_sum_sum_type_split (w.sys P hP) ha hE,
    Core.pushforward_add]

end Setup2

end ZeroEstimates
