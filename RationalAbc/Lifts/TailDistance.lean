import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tail distance for metric-cone combinations

An injectively indexed combination supported on its first two coordinates
reduces to their box sum. A coordinate-wise Lipschitz bound then controls
the error from deleting the remaining coordinates.

The finite-support restriction law and the two-point evaluation law are
explicit hypotheses. This keeps the arithmetic construction independent
of the metric estimate.
-/

open scoped BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]
variable {k : ℕ}

section FiniteSupport

variable {ι : Type*} [DecidableEq ι]

-- Project 11 · P.M87242 · lines 12–22
/-- Extend an indexed family by zero outside the image of its labels. -/
def labelledFamily (c : Fin (k + 2) → ι) (z : Fin (k + 2) → X)
    (a : ι) : X := by
  classical
  exact if h : ∃ i, c i = a then z h.choose else 0

omit [HadamardSpace X] in
-- Project 11 · P.M87242 · lines 18–22
/-- Injective labels recover the original coordinate values. -/
theorem labelledFamily_apply {c : Fin (k + 2) → ι}
    (hc : Function.Injective c) (z : Fin (k + 2) → X)
    (i : Fin (k + 2)) :
    labelledFamily c z (c i) = z i := by
  classical
  have h : ∃ j, c j = c i := ⟨i, rfl⟩
  unfold labelledFamily
  rw [dite_eq_left h, hc h.choose_spec]

omit [HadamardSpace X] in
-- Project 11 · P.M87242 · lines 23–43
/-- The first two labels contain the support of a family with zero tail. -/
theorem labelledFamily_support_subset_pair {c : Fin (k + 2) → ι}
    (hc : Function.Injective c) (z : Fin (k + 2) → X)
    (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) :
    ({c 0, c 1} : Finset ι) ⊆ Finset.univ.image c ∧
      ∀ a ∈ Finset.univ.image c, a ∉ ({c 0, c 1} : Finset ι) →
        labelledFamily c z a = 0 := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  · intro a ha hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [labelledFamily_apply hc]
    apply hz i
    by_contra hi
    have hi' : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases hi' with rfl | rfl <;> simp at hn

-- Project 11 · P.M87242 · lines 12–43
/-- Restrict a finite combination to its first two labels and evaluate it.

The restriction law permits removal of zero entries. The pair law
evaluates a combination on two distinct labels as their box sum. -/
theorem comb_eq_box_of_tail_zero
    {c : Fin (k + 2) → ι} (hc : Function.Injective c)
    (combine : Finset ι → (ι → X) → X)
    (hrestrict : ∀ (S T : Finset ι) (f : ι → X), T ⊆ S →
      (∀ a ∈ S, a ∉ T → f a = 0) → combine S f = combine T f)
    (hpair : ∀ (a b : ι) (f : ι → X), a ≠ b →
      combine {a, b} f = f a ⊞₂ f b)
    (z : Fin (k + 2) → X)
    (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) :
    combine (Finset.univ.image c) (labelledFamily c z) = z 0 ⊞₂ z 1 := by
  have hne : c 0 ≠ c 1 := by
    intro h
    have h01 := hc h
    simp at h01
  obtain ⟨hsub, hzero⟩ := labelledFamily_support_subset_pair hc z hz
  rw [hrestrict _ _ _ hsub hzero, hpair _ _ _ hne,
    labelledFamily_apply hc, labelledFamily_apply hc]

end FiniteSupport

section TailEstimate

-- Project 11 · P.M87242 · lines 52–55
/-- Keep the first two coordinates and replace every tail entry by zero. -/
def truncateTail (z : Fin (k + 2) → X) (v : Fin (k + 2)) : X :=
  if 2 ≤ (v : ℕ) then 0 else z v

omit [HadamardSpace X] in
-- Project 11 · P.M87242 · lines 52–55
theorem truncateTail_eq_zero (z : Fin (k + 2) → X)
    (v : Fin (k + 2)) (hv : 2 ≤ (v : ℕ)) :
    truncateTail z v = 0 := by
  exact ite_eq_left hv

omit [HadamardSpace X] in
-- Project 11 · P.M87242 · lines 58–65
/-- The total coordinate distance to the truncation is exactly the sum
of the radial norms of the deleted coordinates. -/
theorem sum_dist_truncateTail (z : Fin (k + 2) → X) :
    (∑ v, dist (z v) (truncateTail z v)) =
      ∑ i : Fin k, coneNorm (z i.succ.succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : truncateTail z 0 = z 0 := by
    simp [truncateTail]
  have h1 : truncateTail z (0 : Fin (k + 1)).succ =
      z (0 : Fin (k + 1)).succ := by
    simp [truncateTail]
  rw [h0, h1, dist_self, dist_self, zero_add, zero_add]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi : 2 ≤ (i.succ.succ : ℕ) := by
    simp only [Fin.val_succ]
    omega
  rw [truncateTail_eq_zero z _ hi]
  rfl

omit [HadamardSpace X] in
-- Project 11 · P.M87242 · lines 58–66
/-- Each of the `k` deleted coordinates contributes at most `r`. -/
theorem sum_dist_truncateTail_le (z : Fin (k + 2) → X) (r : ℝ)
    (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → coneNorm (z v) ≤ r) :
    (∑ v, dist (z v) (truncateTail z v)) ≤ (k : ℝ) * r := by
  rw [sum_dist_truncateTail]
  calc
    (∑ i : Fin k, coneNorm (z i.succ.succ)) ≤ ∑ _i : Fin k, r := by
      refine Finset.sum_le_sum ?_
      intro i _
      apply hz
      simp only [Fin.val_succ]
      omega
    _ = (k : ℝ) * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Project 11 · P.M54950 · lines 60–61
-- Project 11 · P.M87242 · lines 48–66
/-- A combination that reduces to the box sum on a zero tail and is
1-Lipschitz for the sum of coordinate distances differs from the box sum
of its first two entries by at most `k * r`.

The estimate also covers the empty tail `k = 0`. It requires no separate
nonnegativity hypothesis on `r`. -/
theorem tail_distance
    (comb : (Fin (k + 2) → X) → X)
    (hbox : ∀ z : Fin (k + 2) → X,
      (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) →
        comb z = z 0 ⊞₂ z 1)
    (hlip : ∀ z z' : Fin (k + 2) → X,
      dist (comb z) (comb z') ≤ ∑ v, dist (z v) (z' v))
    (z : Fin (k + 2) → X) (r : ℝ)
    (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → coneNorm (z v) ≤ r) :
    dist (comb z) (z 0 ⊞₂ z 1) ≤ (k : ℝ) * r := by
  have htwo : comb (truncateTail z) = z 0 ⊞₂ z 1 := by
    rw [hbox (truncateTail z) (truncateTail_eq_zero z)]
    simp [truncateTail]
  rw [← htwo]
  exact (hlip z (truncateTail z)).trans (sum_dist_truncateTail_le z r hz)

-- Project 11 · P.M87242 · lines 48–66
/-- Apply the distance estimate to the combination on the actual labels.
The archive gets injectivity from `k + 2 ≤ p`. The argument here works
for any injective labelling once the three combination laws are given. -/
theorem labelled_tail_distance {ι : Type*} [DecidableEq ι]
    {c : Fin (k + 2) → ι} (hc : Function.Injective c)
    (combine : Finset ι → (ι → X) → X)
    (hrestrict : ∀ (S T : Finset ι) (f : ι → X), T ⊆ S →
      (∀ a ∈ S, a ∉ T → f a = 0) → combine S f = combine T f)
    (hpair : ∀ (a b : ι) (f : ι → X), a ≠ b →
      combine {a, b} f = f a ⊞₂ f b)
    (hlip : ∀ z z' : Fin (k + 2) → X,
      dist (combine (Finset.univ.image c) (labelledFamily c z))
           (combine (Finset.univ.image c) (labelledFamily c z')) ≤
        ∑ v, dist (z v) (z' v))
    (z : Fin (k + 2) → X) (r : ℝ)
    (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → coneNorm (z v) ≤ r) :
    dist (combine (Finset.univ.image c) (labelledFamily c z))
      (z 0 ⊞₂ z 1) ≤ (k : ℝ) * r :=
  tail_distance (fun y => combine (Finset.univ.image c) (labelledFamily c y))
    (comb_eq_box_of_tail_zero hc combine hrestrict hpair) hlip z r hz

end TailEstimate

end RationalAbcReading.Lifts.MetricCone
