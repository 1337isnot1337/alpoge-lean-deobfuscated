/- Reading edition
Shows that the cone point attached to profiles and residue data commutes with shifts,
vanishes for the zero profile, and is compatible with addition, scaling, renaming, and
splitting over a sum type.
-/

module
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.C.ConeMomentBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry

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

private theorem shiftIncrement_finsetBoxSum2 {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [c.shift_increment_zero2]
  | cons x l ih => simp [c.shift_increment_box, ih]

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

theorem dimScaleRel {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (hb : ∀ α, IsDecreasingProfile n (b α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (a + b) E = w.coneSum2 P n a E ⊞₂ w.coneSum2 P n b E := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.dimScaleRel (w.sys P hP) ha hb hE,
    Core.shift_increment_box]

theorem cone_sum_smul {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (t : ℝ≥0)
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (t • a) E = t • w.coneSum2 P n a E := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.cone_sum_smul (w.sys P hP) ha t hE, Core.shift_increment_smul]

theorem conePoint_zero_profile {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [conePoint_eq_core_shift w P hP]
  have h0 : Cone.coneSum2 (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.coneSum2
    exact finsetBoxSum_eq_zero_of_forall _ fun α => Cone.layered_digit_sum_zero (w.sys P hP) ((nondegenerate_family_iff.1 hE).1 α)
  rw [h0, Core.shift_increment_zero2]

theorem smul_conePoint_eq_rename {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (g : RenamingGroup)
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    g • w.coneSum2 P n a E = w.coneSum2 P n a fun α => rename2 g (E α) := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, ← Core.shift_increment_renaming_smul2]
  congr 1
  exact (Cone.cone_sum_equivariant_polar (w.sys P hP) ha).eqv g _ hE

theorem cone_sum_sum_type_split {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α))
    {E : σ ⊕ τ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n a E = w.coneSum2 P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.coneSum2 P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, conePoint_eq_core_shift w P hP, Cone.cone_sum_sum_type_split (w.sys P hP) ha hE,
    Core.shift_increment_box]

end Setup2

end ZeroEstimates
