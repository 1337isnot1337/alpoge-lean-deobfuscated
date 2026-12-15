/- Reading edition
Builds a valuation subring from a family of places along an ultrafilter and shows the
family is trivial or lies above a place, with scaled valuations and matching residues.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.PlaceLimit

open ValuedFunctionFields Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def limitValuationSubring (hΦ : EventuallyRingHom2 (U : Filter I) Φ) (Q : ∀ i, Place5 k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.eventually_map_zero2] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.neg2 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.inv2 a] with i g1 g2 hUnitEv
      rw [hUnitEv] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem trivial_or_lies_above (hL : EventuallyGeneratingHom U φ Φ) (Q : ∀ i, Place5 k (F i)) :
    IsEventuallyRegular U Φ Q ∨ ∃ P : Place5 k₀ F₀, IsLimitPlace U Φ Q P := by
  by_cases h : limitValuationSubring U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ limitValuationSubring U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨limitValuationSubring U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).algebraMapMem _

end Limit

theorem val_eq_zero_of_not_integral (L : FunctionFieldInputs) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    (P : Place5 k K) {a : K} (ha : ¬P.OrderAtLeast3 0 a) : P.val a = 0 := by
  unfold Place5.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.dualSpan k K P 0 _ _ (P.bounded_mono232 (by norm_num) hc) (P.ordGe_zero_algebraMap L.valZero c)
  · rfl

section IsLimitPlace

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
  [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : FunctionFieldInputs) (hL : EventuallyGeneratingHom U φ Φ)
  {Q : ∀ i, Place5 k (F i)} {P : Place5 k₀ F₀} (hT : IsLimitPlace U Φ Q P)
include L hL hT

theorem eventually_ord_eq_zero_of_ord_eq_zero {u : F₀} (hu : P.order3 u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).order3 (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.hMemIff k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.hMemIff k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.valuation_order_inv L.existence3 hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.inv2 u, hL.hom.eventually_ne_zero2 hu0] with i g1 g2 hUnitEv hValNeZero10
  rw [hUnitEv] at g2
  have e1 := ((Q i).upperTail_iff_of_ne_zero hValNeZero10).mp ((L.hMemIff k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).upperTail_iff_of_ne_zero (inv_ne_zero hValNeZero10)).mp ((L.hMemIff k (F i) (Q i) _).mp g2)
  rw [(Q i).valuation_order_inv L.existence3 hValNeZero10] at e2
  omega

theorem eventually_uniformizer_valuation_pos : ∀ᶠ i in U, 0 < (Q i).order3 (Φ i P.uniformizer5) := by
  have hz := P.order_uniformizer L.valNeZero
  have hZNeZero6 := P.uniformizer_ne_zero4 L.valNeZero
  have h1 : P.uniformizer5 ∈ P.R := (L.hMemIff k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.uniformizer5⁻¹ ∉ P.R := by
    rw [L.hMemIff k₀ F₀ P, P.upperTail_iff_of_ne_zero (inv_ne_zero hZNeZero6), P.valuation_order_inv L.existence3 hZNeZero6, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.uniformizer5⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.inv2 P.uniformizer5, hL.hom.eventually_ne_zero2 hZNeZero6] with i g1 g2 hUnitEv
  rw [g2, L.hMemIff k (F i) (Q i), (Q i).upperTail_iff_of_ne_zero (inv_ne_zero hUnitEv), (Q i).valuation_order_inv L.existence3 hUnitEv] at g1
  omega

theorem eventually_ord_eq_mul_ord_parameter (f : F₀) : ∀ᶠ i in U, (Q i).order3 (Φ i f) = P.order3 f * (Q i).order3 (Φ i P.uniformizer5) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.eventually_map_zero2] with i hi
    rw [hf, hi, (Q i).valuation_order_zero, P.valuation_order_zero, zero_mul]
  set z := P.uniformizer5
  have hz := P.order_uniformizer L.valNeZero
  have hZNeZero6 : z ≠ 0 := P.uniformizer_ne_zero4 L.valNeZero
  set n := P.order3 f
  have hzpowNeZero : z ^ (-n) ≠ 0 := zpow_ne_zero _ hZNeZero6
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf hzpowNeZero
  have hu : P.order3 (f * z ^ (-n)) = 0 := by
    rw [L.existence3 k₀ F₀ P _ _ hf hzpowNeZero, P.order_zpow2 L.existence3 hZNeZero6, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ hZNeZero6, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [eventually_ord_eq_zero_of_ord_eq_zero U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.eventually_zpow z n,
    hL.hom.eventually_ne_zero2 hu0, hL.hom.eventually_ne_zero2 hZNeZero6] with i g1 g2 hUnitEv hValNeZero10 hSizeBound9
  rw [hfu, g2, hUnitEv, L.existence3 k (F i) (Q i) _ _ hValNeZero10 (zpow_ne_zero _ hSizeBound9), g1,
    (Q i).order_zpow2 L.existence3 hSizeBound9, zero_add]

theorem val_eq_measure (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.OrderAtLeast3 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.OrderAtLeast3 1 g := P.sub_val_upperTail L.valMul hf
    filter_upwards [eventually_ord_eq_mul_ord_parameter U L hL hT g, eventually_uniformizer_valuation_pos U L hL hT, hL.hom.sub2 f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.eventually_eq_zero_iff g] with i g1 g2 hUnitEv hValNeZero10 hSizeBound9
    apply (Q i).val_eq_measure L.existence3 L.dualSpan L.valZero L.valMul
    rw [← hValNeZero10, ← hUnitEv]
    rcases hg with hg | hg
    · exact Or.inl (hSizeBound9.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.hMemIff k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.eventually_map_zero2] with i g1 g2
    rw [val_eq_zero_of_not_integral L P hf, g2]
    exact val_eq_zero_of_not_integral L (Q i) fun h => g1 ((L.hMemIff k (F i) (Q i) _).mpr h)

end IsLimitPlace

end PlaceLimit

open PlaceLimit in
theorem place_limit_step : PlaceLimitStep := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨trivial_or_lies_above U hL Q, fun P hT f => ?_⟩
  filter_upwards [eventually_uniformizer_valuation_pos U L hL hT, eventually_ord_eq_mul_ord_parameter U L hL hT f, val_eq_measure U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
