/- Reading edition
Combines integral closure, rational place, and pole existence hypotheses to establish the
gap count, integral closedness, and common denominator property for functions regular away
from a place.
-/

import P.GeometricBounds.D.DimensionFromDistinctLaurentOrders
import P.GeometricBounds.G.GapCountFromEventualGrowth
import P.GeometricBounds.R.RegularityAwayFromALaurentPlace

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

theorem regularOff_properties_of_pole : PoleGivesRegularRing := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨hStepError, hfd, hRealization⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ order_map_algebra_map_eq_zero3 j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y hStepError hfd
  have off := regularOff_iff_isIntegral hy h
  have rescaleUnit : ∀ f, ∃ c ≠ 0, IsRegularAwayFromCenter j c ∧ IsRegularAwayFromCenter j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, IsRegularAwayFromCenter j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := order_nonpos_of_regular_off hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, isIntegrallyClosed_regularOff hr hy h inferInstance, rescaleUnit⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact order_nonpos_of_regular_off hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, IsRegularAwayFromCenter j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, hAtZero3, e⟩ ⟨f', hf', hEvalNeZero6, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero hAtZero3 hEvalNeZero6, by rw [order_map_mul j hAtZero3 hEvalNeZero6, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := rescaleUnit t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := order_map_mul j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (encard_gaps_of_eventual_count S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (hRealization.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | hAtZero3
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, hAtZero3, e⟩
  have hO : {n : ℤ | ∃ v ∈ polePowerSpace k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ polePowerSpace k y m ↔ IsRegularAwayFromCenter j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun hWitness => ?_
      rw [isIntegral_div_pow_iff_order_le hP h hWitness, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, hWitness, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 hWitness).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 hWitness).1, v0, e⟩, ((this v i e).1 hWitness).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, hWitness, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨hWitness, hi⟩, v0, e⟩
  rw [(finrank_eq_ncard_orders (j : K →+ k⸨X⸩) j.injective (map_smul9 j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end ArithmeticCore.MilnorWood2.Field
