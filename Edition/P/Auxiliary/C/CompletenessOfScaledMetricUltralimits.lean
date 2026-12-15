/- Reading edition
Constructs coordinatewise approximations with geometric error bounds to prove completeness
of scaled metric ultralimits of complete spaces.
-/

module

public import P.Auxiliary.L.LipschitzMapsOnMetricUltralimits

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MetricUltralimit2
open MetricUltralimit CompleteCATZeroSpace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}

theorem exists_limit_of_scaled_geometric_steps {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (c : ℝ) (z : ℕ → Z)
    (h : ∀ n, |c| * dist (z n) (z (n + 1)) ≤ 1 / 2 ^ n) : ∃ y, ∀ n, |c| * dist (z n) y ≤ 2 / 2 ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨z 0, fun n => by rw [abs_zero, zero_mul]; positivity⟩
  have hpos : 0 < |c| := abs_pos.2 hc
  have hStepDistLe : ∀ n, dist (z n) (z (n + 1)) ≤ 2 / |c| / 2 / 2 ^ n := fun n =>
    ((le_div_iff₀' hpos).2 (h n)).trans_eq (by field_simp)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hStepDistLe)
  refine ⟨y, fun n => (le_div_iff₀' hpos).1 ?_⟩
  exact (dist_le_of_le_geometric_two_of_tendsto hStepDistLe hy n).trans_eq (by field_simp)

theorem exists_eventual_geometric_approx [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hu : ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (u (n + 1) i) ≤ 1 / 2 ^ n) :
    ∃ y : ∀ i, X i, ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (y i) ≤ 2 / 2 ^ n := by
  obtain ⟨m, hm, hStepDistLe⟩ := exists_enat_cutoff 𝒰 _ hu
  have hMinToNat : ∀ i (n : ℕ), n ≤ m i → (min (n : ℕ∞) (m i)).toNat = n := fun i n hn => by
    rw [min_eq_left hn, ENat.toNat_natCast]
  have hExistsScaledApprox : ∀ i, ∃ y, ∀ n : ℕ, |s i| * dist (u (min (n : ℕ∞) (m i)).toNat i) y ≤ 2 / 2 ^ n := fun i => by
    refine exists_limit_of_scaled_geometric_steps (s i) (fun n : ℕ => u (min (n : ℕ∞) (m i)).toNat i) fun n => ?_
    rcases lt_or_ge (n : ℕ∞) (m i) with hn | hn
    · rw [hMinToNat i n hn.le, hMinToNat i (n + 1) (Order.add_one_le_of_lt hn)]
      exact hStepDistLe i n hn
    · rw [min_eq_right hn, min_eq_right (hn.trans (Nat.cast_le.2 n.le_succ)), dist_self, mul_zero]
      positivity
  choose y hy using hExistsScaledApprox
  exact ⟨y, fun n => (hm n).mono fun i hi => by simpa only [hMinToNat i n hi] using hy i n⟩

theorem complete_space_ultralimit [∀ i, CompleteSpace (X i)] : CompleteSpace (MetricUltralimit 𝒰 X o s) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / 2 ^ n) (fun n => by positivity)
    fun p hp => ?_
  choose u hu using fun n => SeparationQuotient.surjective_mk (p n)
  obtain rfl : p = fun n => mk (u n) := funext fun n => (hu n).symm
  obtain ⟨y, hy⟩ := exists_eventual_geometric_approx (s := s) (fun n => (u n).val) fun n =>
    (tendsto_dist_ultraproduct (u n) (u (n + 1))).eventually_le_const (hp n n (n + 1) le_rfl n.le_succ)
  let q : BoundedUltralimitFamily 𝒰 X o s := ⟨y, bounded_of_scaled_dist_le (u 0) ((hy 0).mono fun i hi => by rwa [dist_comm])⟩
  refine ⟨mk q, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_of_tendsto (tendsto_dist_ultraproduct (u n) q) (hy n)) ?_)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

end AuxiliaryTheory.MetricUltralimit2
