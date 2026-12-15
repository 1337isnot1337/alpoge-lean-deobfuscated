/- Reading edition
Derives a further model statement from the arithmetic inputs, the graded family property,
and the supplied local ring data, by unpacking the ring package and working with a padded
tuple of sections.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem integral_model_of_rings : BranchGeneratorStep := by
  intro k l hF L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ
  have hC := k.saturated_of_lift_base
  obtain ⟨r1, r2⟩ := l.rings L Ω F t ht X b S M hM
  obtain ⟨f1, -⟩ := hF L Ω F t ht ι s hs.1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs.1
  have hg : ∀ β, branchGenerator2 M s β ≠ 0 ∧ branchGenerator2 M s β ∈ Set.range s ∧ ∀ j, s j / branchGenerator2 M s β ∈ M.CoordPolynomial β := fun β => by
    refine Classical.epsilon_spec (p := fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.CoordPolynomial β) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (componentPlaceValuationSubring M β).valuation (s i))
      ⟨i₀, Finset.mem_univ _⟩
    have hp : 0 < (componentPlaceValuationSubring M β).valuation (s i) :=
      lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))
    refine ⟨s i, (map_ne_zero _).1 hp.ne', ⟨i, rfl⟩, fun j => (hΦ _ (hs.2 j i) β).elim id fun h => ?_⟩
    have := ((r2 β).2.2.2 _ h).2.2.1
    rw [inv_inv] at this
    refine this (((componentPlaceValuationSubring M β).valuation_le_one_iff _).1 ?_)
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le'
  have hSupEq : ∀ β : S.ComponentPlace, M.v β.1 (branchGenerator2 M s β) = Finset.univ.sup fun e => M.v β.1 (s e) := fun β => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg β
    refine le_antisymm (hi ▸ Finset.le_sup (f := fun e => M.v β.1 (s e)) (Finset.mem_univ i))
      (Finset.sup_le fun e _ => ?_)
    have := (h2 e).2.1
    rwa [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))] at this
  have ho : ∀ x : Place5 Ω F, x.order3 (branchGenerator2 M s (M.sp x)) = low s x := fun x => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    obtain ⟨-, a1, ⟨j, hj, a2⟩, -⟩ := f1 x
    have a3 := (h2 j).1 x (M.over_sp x)
    have ha1 := a1 i
    rw [hi, x.upperTail_iff_of_ne_zero h0] at ha1
    rw [x.upperTail_iff_of_ne_zero (div_ne_zero hj h0), x.order_div9 hC.existence3 hj h0] at a3
    omega
  have hG : CompatibleLocalGenerators M (branchGenerator2 M s) := by
    refine ⟨fun β => (hg β).1, fun β => ?_, fun i P P' => (hSupEq ⟨i, P⟩).trans (hSupEq ⟨i, P'⟩).symm,
      (poleDivisor Ω s).finite_support.subset fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hg (S.other4 β)).2.1
      exact hj ▸ (hg β).2.2 j
    · rw [Set.mem_setOf_eq, ho] at hx
      simpa [(f1 x).1] using hx
  obtain ⟨hOneFirst, hOneSecond, -⟩ := l.one L Ω F t ht X b S M hM _ hG
  refine ⟨hG, ?_, fun β => (hg β).2, fun i => ?_, fun x => ?_⟩
  · ext x
    rw [hOneFirst x _ (M.over_sp x), ho, (f1 x).1]
  · obtain ⟨P⟩ := (hC.liftExt L (S.K i)).nonempty
    obtain ⟨e, he⟩ := (hg ⟨i, P⟩).2.1
    exact ⟨(l.deg L Ω F t ht X b S M hM _ hG).2.2 (s e) (fun β => (hg β).2.2 e) i
      (he ▸ (hOneSecond ⟨i, P⟩).2.2.1.symm), (hOneSecond ⟨i, P⟩).2.2.1.trans (hSupEq ⟨i, P⟩)⟩
  · obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    refine le_antisymm (Finset.sup_le fun e _ => ?_)
      (hi ▸ Finset.le_sup (f := fun e => b.1 (x.val (s e / x.uniformizer5 ^ low s x))) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := ((r1 x).1 _).1 ((r1 x).2.2.2 _ (M.over_sp x) _ (h2 e)).1
    have a3 := (divide_uniformizer_power_unit hC x h0).2.1
    rw [ho] at a3
    rw [← div_mul_div_cancel₀ h0, x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul a1 (Or.inr a3.ge), map_mul]
    exact mul_le_of_le_one_left' a2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
