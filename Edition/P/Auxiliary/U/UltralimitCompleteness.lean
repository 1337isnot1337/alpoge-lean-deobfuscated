/- Reading edition
Proves that scaled metric ultralimits of complete spaces are complete, using sequences
with geometrically shrinking scaled steps and constructing an eventual limit
coordinatewise along the ultrafilter.
-/

module

public import P.Auxiliary.M.MetricUltralimitDistances

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeodesicGeometry2
open MetricUltralimit CompleteCATZeroSpace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}

theorem exists_limit_of_scaled_geometric_steps {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (c : ℝ) (z : ℕ → Z)
    (h : ∀ n, |c| * dist (z n) (z (n + 1)) ≤ 1 / 2 ^ n) :
    ∃ y, ∀ n, |c| * dist (z n) y ≤ 2 / 2 ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨z 0, fun n => by rw [abs_zero, zero_mul]; positivity⟩
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hz : ∀ n, dist (z n) (z (n + 1)) ≤ 2 / |c| / 2 / 2 ^ n := fun n => by
    rw [show 2 / |c| / 2 / 2 ^ n = 1 / 2 ^ n / |c| by field_simp, le_div_iff₀ hc', mul_comm]
    exact h n
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hz)
  refine ⟨y, fun n => ?_⟩
  calc |c| * dist (z n) y ≤ |c| * (2 / |c| / 2 ^ n) := by
        gcongr; exact dist_le_of_le_geometric_two_of_tendsto hz hy n
    _ = 2 / 2 ^ n := by field_simp

theorem exists_eventual_geometric_approx [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hu : ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (u (n + 1) i) ≤ 1 / 2 ^ n) :
    ∃ y : ∀ i, X i, ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (y i) ≤ 2 / 2 ^ n := by
  classical
  let P : I → ℕ → Prop := fun i m => ∀ j < m, |s i| * dist (u j i) (u (j + 1) i) ≤ 1 / 2 ^ j
  let z : ∀ i, ℕ → X i := fun i n => u (Nat.findGreatest (P i) n) i
  have hz : ∀ i n, |s i| * dist (z i n) (z i (n + 1)) ≤ 1 / 2 ^ n := by
    intro i n
    dsimp only [z]
    rw [Nat.findGreatest_succ]
    split_ifs with hn
    · rw [Nat.findGreatest_eq fun j hj => hn j (by omega)]
      exact hn n n.lt_succ_self
    · rw [dist_self, mul_zero]; positivity
  choose y hy using fun i => exists_limit_of_scaled_geometric_steps (s i) (z i) (hz i)
  refine ⟨y, fun n => ?_⟩
  have hP : ∀ᶠ i in (𝒰 : Filter I), P i n := by
    have := (eventually_all_finset (Finset.range n)).2 fun j _ => hu j
    filter_upwards [this] with i hi j hj using hi j (Finset.mem_range.2 hj)
  filter_upwards [hP] with i hi
  have := hy i n
  dsimp only [z] at this
  rwa [Nat.findGreatest_eq hi] at this

theorem complete_space_ultralimit [∀ i, CompleteSpace (X i)] : CompleteSpace (MetricUltralimit 𝒰 X o s) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / 2 ^ n)
    (fun n => by positivity) fun v hvDist => ?_
  choose x hx' using fun n => SeparationQuotient.surjective_mk (v n)
  have hx : ∀ n, mk (x n) = v n := hx'
  have hxDistEventually : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      |s i| * dist ((x n).val i) ((x (n + 1)).val i) ≤ 1 / 2 ^ n := fun n => by
    have hlt : dist (mk (x n)) (mk (x (n + 1))) < 1 / 2 ^ n := by
      rw [hx, hx]; exact hvDist n n (n + 1) le_rfl n.le_succ
    exact ((tendsto_dist_ultraproduct (x n) (x (n + 1))).eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  obtain ⟨y, hy⟩ := exists_eventual_geometric_approx (fun n => (x n).val) hxDistEventually
  have hb : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) ((x 0).val i) ≤ 2 :=
    (hy 0).mono fun i h => by simpa [dist_comm] using h
  let Y : BoundedUltralimitFamily 𝒰 X o s := ⟨y, bounded_of_scaled_dist_le (x 0) hb⟩
  refine ⟨mk Y, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
    (fun n => ?_) ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))⟩
  rw [← hx]
  exact le_of_tendsto (tendsto_dist_ultraproduct (x n) Y) (hy n)

end AuxiliaryTheory.GeodesicGeometry2
