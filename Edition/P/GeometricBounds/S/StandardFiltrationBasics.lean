/- Reading edition
Establishes that a standard filtration ring equals the span of its basis, expands elements
of bounded pole order in that basis, characterizes monic elements as shifts, and is
preserved under base change.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : SaturatedFiltration R g}

theorem mul_mem_span_f (hC : C.IsStandard) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [smul_mul_assoc2]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [mul_smul_comm2]; exact Submodule.smul_mem _ _ h

theorem mem_ring_iff_mem_span (hC : C.IsStandard) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), algebraMap_mul_eq_smul2, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact mul_mem_span_f hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact smul_mem4 r hx

theorem eventual_coeff_expansion (hC : C.IsStandard) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.order_nonpos_and_gap_encard_eq
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.coeffSingle i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ hj2
      by_cases hj : j ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.coeffSingle i hi j hj, ite_eq_right hj2, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem expansion_of_pole_order_le (hC : C.IsStandard) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : PoleOrderLe m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((eventual_coeff_expansion hC ((mem_ring_iff_mem_span hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem coeff_f_eq_zero_of_lt2 (hC : C.IsStandard) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.coeffSingle j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem monic_mem_iff_shift (hC : C.IsStandard) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ IsMonicPole k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (expansion_of_pole_order_le hC hy hm.toPoleOrderLe2).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => smul_mem4 _ (hf j)), IsMonicPole.add_lower_order
      ⟨by rw [hC.coeffSingle k hk' k hk', ite_eq_left rfl], fun n hn => coeff_f_eq_zero_of_lt2 hC k n hn (by omega)⟩
      (PoleOrderLe.finset_sum15 fun j _ => PoleOrderLe.smul _ fun n hn => coeff_f_eq_zero_of_lt2 hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem map_mem_span_map (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    laurentMap4 ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [mapLattice_smul]; exact Submodule.smul_mem _ _ hx

theorem isStandard_map3 (hC : C.IsStandard) (ρ : R →+* R') : (C.map ρ).IsStandard where
  card := hC.card
  range := hC.range
  one := (congrArg (laurentMap4 ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (laurentMap4 ρ) (hC.zero j hj)).trans (map_zero _)
  coeffSingle j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.coeffSingle j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (laurentMap4 ρ) (C.f i) (C.f j)) ▸ map_mem_span_map ρ (hC.mul i j)

theorem standard_filtration_span_holds : StandardFiltrationSpan := by
  intro g R _ C hC
  exact ⟨mem_ring_iff_mem_span hC, fun _ hy _ hm => expansion_of_pole_order_le hC hy hm, coeff_f_eq_zero_of_lt2 hC,
    fun _ hk => monic_mem_iff_shift hC hk, fun _ _ ρ => ⟨isStandard_map3 hC ρ, fun y hy =>
      (mem_ring_iff_mem_span (isStandard_map3 hC ρ) _).2 (map_mem_span_map ρ ((mem_ring_iff_mem_span hC y).1 hy))⟩⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
