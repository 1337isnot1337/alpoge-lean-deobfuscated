/- Reading edition
Builds least upper bounds of shifted antitone families of saturated subobjects. Computes
their lattice volume as an integral of growth rates, corrected by the coordinate count on
negative parameters.
-/

module
public import P.Auxiliary.L.LatticeVolumeLimits
import P.Auxiliary.M.MidpointConvexityAndAntitoneIntegrals

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RelShift
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def pairing_radical_bound (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.scale2 (-a) (T.o.pow ι)) ((fun b => T.scale2 (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_truncated_shifts {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (pairing_radical_bound A a c) ↔ T.scale2 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale2 (-b) (A b) ≤ U := by
  simp [pairing_radical_bound, upperBounds_insert, mem_upperBounds]

theorem shift_unit_upperBound_truncated (hA : ∀ b, T.isIntegralSaturated (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.scale2 (-d) (T.o.pow ι) ∈ upperBounds (pairing_radical_bound A a c) :=
  mem_upperBounds_truncated_shifts.2 ⟨shift_antitone (neg_le_neg ha) base_pow_mem_closed, fun b hb =>
    ((shift_le_shift_iff _ (hA b).1 base_pow_mem_closed).2 (hA b).2.1).trans (shift_antitone (neg_le_neg (hb.trans hc)) base_pow_mem_closed)⟩

theorem exists_lattice_lub_truncated (hA : ∀ b, T.isIntegralSaturated (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (pairing_radical_bound A a c) N := by
  refine exists_lub_directed (φ := -a) ?_ (Set.mem_insert _ _) (shift_mem_lattice _ (T.base_mem_closed ι))
    (shift_unit_upperBound_truncated hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [shift_unit_mem _, T.tensorPow_mem _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone_truncated_lub (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem mul_growthRate_right_le_rel (hA : ∀ b, T.isIntegralSaturated (A b)) (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.growthRate (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.scale2 (-x) (T.o.pow ι) = T.scale2 (-y) (T.scale2 (y - x) (T.o.pow ι)) := by rw [shift_shift_unit]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.growthRate (A y)) = T.rel (T.scale2 (-y) (A y)) (T.scale2 (-x) (T.o.pow ι)) := by
        rw [e, rel_tensor_self _ (hA y).1 (shift_unit_mem _), rel_shift_unit_eq_self_of_saturated (hA y) (sub_nonneg.2 h),
          rel_self_shift_eq_mul_growthRate (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.rel_mono_left ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.rel_anti_right _ ((hN x).2 (shift_unit_upperBound_truncated hA hx le_rfl)))

theorem rel_le_mul_growthRate_left (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.growthRate (A x)) := by
  have term : ∀ b ≤ x, T.scale2 (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.scale2 (-y) (A x) := (hN y).2 <| mem_upperBounds_truncated_shifts.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((shift_le_shift_iff _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (shift_antitone (neg_le_neg hb) (hA x).1)⟩
  have e : T.scale2 (-x) (A x) = T.scale2 (-y) (T.scale2 (y - x) (A x)) := by rw [← shift_add5 _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.scale2 (-y) (A x)) (N x) := T.rel_mono_left up _
    _ = T.rel (T.scale2 (-y) (A x)) (N x) := T.rel_sup_left_comm _ _
    _ ≤ T.rel (T.scale2 (-y) (A x)) (T.scale2 (-x) (A x)) := T.rel_anti_right _ (term x le_rfl)
    _ = _ := by rw [e, rel_tensor_self _ (hA x).1 (T.tensorPow_mem _ _ (hA x).1), rel_self_shift_eq_mul_growthRate (hA x) (sub_nonneg.2 h)]

theorem antitone_growthRate (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) : Antitone fun b => T.growthRate (A b) := fun b _ h =>
  ENNReal.toReal_mono (rel_tensor_pow_ne_top (hA b).2.1 zero_le_one) (T.rel_mono_left (anti h) _)

theorem volume_truncated_lub_eq_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toMeasuredLattice.volume3 (N c) = a * Fintype.card ι + ∫ b in a..c, T.growthRate (A b) := by
  have hNEqTensorPow : N a = T.scale2 (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, shift_unit_upperBound_truncated hA le_rfl le_rfl⟩)
  have key : T.toMeasuredLattice.volume3 (N c) - T.toMeasuredLattice.volume3 (N a) = _ :=
    sub_eq_intervalIntegral_of_antitone (antitone_growthRate hA anti) hc fun x y hx h => by
      have l₁ := mul_growthRate_right_le_rel hA hN hx h
      have l₂ := rel_le_mul_growthRate_left hA anti hN h
      rw [rel_eq_ofReal_volume_sub (hL y) (hL x) (monotone_truncated_lub hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (volume_mono (hL y) (hL x) (monotone_truncated_lub hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [hNEqTensorPow, volume_shift _ (T.base_mem_closed ι), MeasuredLattice.height_origin] at key
  linarith
end Window

theorem integral_eq_sum {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem exists_lub_volume_eq_tail_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale2 (-a) (T.o.pow ι)) (Set.range fun b => T.scale2 (-b) (A b))) M ∧
      T.toMeasuredLattice.volume3 M = ∫ b in Set.Ioi a, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lattice_lub_truncated hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, volume3⟩ := exists_lub_of_volume_tendsto (fun n : ℕ => hL n) (fun _ _ h => monotone_truncated_lub hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (antitone_growthRate hA anti).intervalIntegrable step.intervalIntegrable,
        integral_eq_sum ha n.cast_nonneg step, volume_truncated_lub_eq_integral hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.scale2 (-a) (T.o.pow ι)) (Set.range fun b => T.scale2 (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, volume3⟩

theorem exists_lub_volume_eq_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n ∧
      T.toMeasuredLattice.volume3 n = ∫ b, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub volume3 using fun k : ℕ => exists_lub_volume_eq_tail_integral hA anti int (neg_nonpos.2 k.cast_nonneg)
  have hAntitone5 : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(shift_antitone (by simpa using h) base_pow_mem_closed).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, hIndexSpec, hLimit5⟩ := exists_glb_of_volume_tendsto hM hAntitone5 (lim.congr fun k => (volume3 k).symm)
  refine ⟨n, hn, ⟨T.closure3 ι hn, ?_, fun B hB ub => le_of_le_joinShiftedUnit (T.closure3 ι hn) hB fun k => ?_⟩, hLimit5⟩
  · rintro _ ⟨b, rfl⟩
    exact hIndexSpec.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (hIndexSpec.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end AuxiliaryTheory.RelShift
