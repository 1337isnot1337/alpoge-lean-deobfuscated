/- Reading edition
Shows that decreasing profiles are closed under addition, scaling and list sums. It
deduces that layered digit sums and cone constructions turn sums of profiles into iterated
combinations of the individual terms.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.AuxiliaryBounds.F.FoldedApproximationCombination

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem IsDecreasingProfile.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  unfold IsDecreasingProfile at *
  obtain ⟨haMeasurable, ⟨aBound, hActBound2⟩, haPointwise2, haTail⟩ := ha
  obtain ⟨minWeight, ⟨wittMat, hBb⟩, hFourthRoots, hChartExists⟩ := hb
  refine ⟨fun m => (haMeasurable m).add (minWeight m), ⟨aBound + wittMat, fun m μ => add_le_add (hActBound2 m μ) (hBb m μ)⟩,
    fun m μ => add_le_add (haPointwise2 m μ) (hFourthRoots m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [haTail m hm, hChartExists m hm, add_zero]

theorem IsDecreasingProfile.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  unfold IsDecreasingProfile at *
  obtain ⟨haMeasurable, ⟨aBound, hActBound2⟩, haPointwise2, haTail⟩ := ha
  refine ⟨fun m => (haMeasurable m).const_smul t, ⟨t * aBound, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * aBound
    exact mul_le_mul_of_nonneg_left (hActBound2 m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (haPointwise2 m μ) (by positivity)
  · show t • a m = 0
    rw [haTail m hm, _root_.smul_zero]

private theorem bounded_step_zero (n : ℕ) : IsDecreasingProfile n 0 := by
  unfold IsDecreasingProfile
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem bounded_step_list_sum {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, IsDecreasingProfile n (f i)) :
    IsDecreasingProfile n (l.map f).sum := by
  induction l with
  | nil => exact bounded_step_zero n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem foldr_map_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, AuxiliaryTheory.MetricCone.box_zero]

theorem Core.shift_increment_foldr_box_add {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.shiftIncrement ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.shiftIncrement (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.shift_increment_zero2
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.shift_increment_box, ih, List.map_cons, List.foldr_cons]

theorem layeredDigitSum_list_sum {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, IsDecreasingProfile n (f i)) :
    layeredDigitSum S n (l.map f).sum E = (l.map fun i => layeredDigitSum S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.layered_digit_sum_zero S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.weighted_sum_add S (hl i List.mem_cons_self)
      (bounded_step_list_sum f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : Setup2)

theorem Setup2.cone_finset_weighted_sum (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, IsDecreasingProfile n (a i)) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    w.cone2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = coneSum s fun i => c i • w.cone2 P n (a i) E := by
  have hSumEqListSum : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold Setup2.cone2
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [hSumEqListSum, layeredDigitSum_list_sum (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.shift_increment_foldr_box_add]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.layeredDigitSum_smul (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.shift_increment_smul]
  · simp only [dif_neg h7, AuxiliaryTheory.MetricCone.smul_zero2]
    exact (foldr_map_zero s.toList).symm

theorem Setup2.firstMoment_finsetBoxSum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).mean2 = 0) :
    (coneSum s fun i => c i • y i).mean2 = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).mean2 = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).mean2 = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l
    induction l with
    | nil => intro _; exact firstMoment_zero
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, Filtration2.degree_box, Filtration2.degree_smul, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end ZeroEstimates
