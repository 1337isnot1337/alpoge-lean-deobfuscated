/- Reading edition
Shows that integer step filtrations are closed under box addition, natural scaling, and
integer translation, and expresses inner products and moments as finite sums.
-/

module

public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels.Filtration6
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {z z' : Filtration2 L}

def HasIntegerSteps (z : Filtration2 L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem HasIntegerSteps.bounded2 (h : HasIntegerSteps z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    SupportedIn z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem HasIntegerSteps.iSup_inf_steps_eq_iSup_int (h : HasIntegerSteps z) (h' : HasIntegerSteps z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem HasIntegerSteps.box_step_eq_iSup_int (h : HasIntegerSteps z) (h' : HasIntegerSteps z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [Filtration2.box_step_eq_iSup_int]
  simp only [h.iSup_inf_steps_eq_iSup_int h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have target_matches : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [target_matches])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem HasIntegerSteps.box (h : HasIntegerSteps z) (h' : HasIntegerSteps z') : HasIntegerSteps (z ⊞₂ z') := fun c => by
  rw [h.box_step_eq_iSup_int h', h.box_step_eq_iSup_int h', Int.ceil_intCast]

theorem bounded_box {R R' : ℝ} (h : SupportedIn z R) (h' : SupportedIn z' R') : SupportedIn (z ⊞₂ z') (R + R') where
  low c hc := by
    have := inf_step_le_box_step_add z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [Filtration2.box_step_eq_iSup_int]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem ceil_ceil_div_nat (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem HasIntegerSteps.topPath : HasIntegerSteps (0 : Filtration2 L) := fun a => by
  simp only [zero_step, Int.cast_nonpos, Int.ceil_nonpos]

theorem HasIntegerSteps.smul (h : HasIntegerSteps z) (n : ℕ) : HasIntegerSteps ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, MetricCone.zero_smul2]
    exact HasIntegerSteps.topPath
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [smul_step_of_ne_zero ne, smul_step_of_ne_zero ne, h, h (_ / _), NNReal.coe_natCast, ceil_ceil_div_nat a hn]

theorem HasIntegerSteps.translate2 (h : HasIntegerSteps z) (q : ℤ) : HasIntegerSteps (z.translate2 q) := fun a => by
  rw [step_translate, step_translate, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_eq_sum_of_ceil_invariant {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem HasIntegerSteps.inner_eq_sum_indicator_sub_moment (h : HasIntegerSteps z) {R : ℕ} (hR : SupportedIn z R) (y : Filtration2 L) :
    pairing2 z y = -R * y.mean2 + ∑ i ∈ Finset.range (2 * R), pairing2 (indicator2 (z.step (R - i))) y := by
  have := integral_eq_sum_of_ceil_invariant (g := fun a => pairing2 (indicator2 (z.step a)) y) (fun a => by rw [← h a])
    (intervalIntegrable_inner_indicator z y) R (2 * R)
  rw [inner_eq_integral_of_step_bounds R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem HasIntegerSteps.inner_indicator_add_eq_step_sum (h : HasIntegerSteps z) {R : ℕ} (hR : SupportedIn z R) (S : L) :
    pairing2 (indicator2 S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [inner_comm (indicator2 S), h.inner_eq_sum_indicator_sub_moment hR, degree_indicator, inner_indicator_indicator, inf_comm S]
  ring

theorem HasIntegerSteps.state_comparison_of_same_subset (h : HasIntegerSteps z) {R : ℕ} (hR : SupportedIn z R) :
    z.mean2 + R * mass2 L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [inner_indicator_top, top_inf_eq, mass2] using h.inner_indicator_add_eq_step_sum hR ⊤

private theorem sum_sum_min_eq_weighted_sum (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem HasIntegerSteps.norm_sq_eq_weighted_step_sum (h : HasIntegerSteps z) {R : ℕ} (hR : SupportedIn z R) :
    norm2 z ^ 2 = R ^ 2 * mass2 L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have tensorPowBinomTerm : ∀ i : ℕ, pairing2 (indicator2 (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.inner_indicator_add_eq_step_sum hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← inner_self, h.inner_eq_sum_indicator_sub_moment hR]
  simp only [tensorPowBinomTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sum_min_eq_weighted_sum fun i => val (z.step (R - i)), split, ← h.state_comparison_of_same_subset hR]
  ring

end AuxiliaryTheory.LocalModels.Filtration6
