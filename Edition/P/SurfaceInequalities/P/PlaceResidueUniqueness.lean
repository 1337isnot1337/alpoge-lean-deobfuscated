/- Reading edition
Develops basic facts about the order-at-least predicate at a place, including closure
under negation and subtraction, that x − c of positive order determines c uniquely, and
the transcendence of nonconstant elements.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.PlaceResidues

open ValuedFunctionFields

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem bounded_mono232 (P : Place5 k K) {m n : ℤ} {a : K} (h : P.OrderAtLeast3 n a) (hmn : m ≤ n) : P.OrderAtLeast3 m a := by
  unfold Place5.OrderAtLeast3 at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem transcendental_of_ne_algebra_map [IsCurveFunctionField k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have hMinpolyDegOne := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x hMinpolyDegOne
  exact hx c hc.symm

variable [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem ordGe_zero_algebraMap (P : Place5 k K) (c : k) : P.OrderAtLeast3 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.valZero k K P c hc).ge

theorem not_order_ge_one_of_constant_ne_zero (P : Place5 k K) {c : k} (hc : c ≠ 0) : ¬P.OrderAtLeast3 1 (algebraMap k K c) := by
  unfold Place5.OrderAtLeast3
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.valZero k K P c hc] at h
    exact absurd h (by norm_num)

theorem bounded_neg7 (P : Place5 k K) {n : ℤ} {a : K} (h : P.OrderAtLeast3 n a) : P.OrderAtLeast3 n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.existence3 k K P _ _ ((map_ne_zero _).mpr h1) ha, L.valZero k K P _ h1, zero_add]
  exact h

theorem bounded_sub8 (P : Place5 k K) {n : ℤ} {a b : K} (ha : P.OrderAtLeast3 n a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.dualSpan k K P n a _ ha (bounded_neg7 L P hb)

theorem residue_constant_unique (P : Place5 k K) (x : K) {c c' : k} (h : P.OrderAtLeast3 1 (x - algebraMap k K c))
    (h' : P.OrderAtLeast3 1 (x - algebraMap k K c')) : c' = c := by
  by_contra hNonzero
  have hd := bounded_sub8 L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact not_order_ge_one_of_constant_ne_zero L P (sub_ne_zero.mpr (Ne.symm hNonzero)) hd

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.PlaceResidues

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields PlaceResidues

theorem valuation_power_relation_holds : FrameOrderPropertiesReduction := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (Place5 k K) := L.liftExt k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.poleDegree k K X.x hnc).1
  refine ⟨transcendental_of_ne_algebra_map X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.finiteSupport2 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro hCond
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have hValSubNegOne : ∀ c : k, y.order3 (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.OrderAtLeast3 (-1) (X.x - algebraMap k K c) :=
        bounded_sub8 L y (hb.inf y) (bounded_mono232 y (ordGe_zero_algebraMap L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply hCond
      have h0 : y.OrderAtLeast3 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.dualSpan k K y 0 _ _ h0 (ordGe_zero_algebraMap L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, hValSubNegOne⟩
    have := hK 1 0 one_ne_zero (by simpa using (hValSubNegOne 0).trans_ne (by norm_num))
    have h0 := hValSubNegOne 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.OrderAtLeast3 0 (X.x - algebraMap k K c) := bounded_mono232 y hc (by norm_num)
    have hx : y.OrderAtLeast3 0 X.x := by
      have := L.dualSpan k K y 0 _ _ hc0 (ordGe_zero_algebraMap L y c)
      rwa [sub_add_cancel] at this
    have hyValEq : y.val X.x = c := by
      have hex : ∃ c' : k, y.OrderAtLeast3 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold Place5.val
      simp only [hex, ↓reduceDIte]
      exact residue_constant_unique L y X.x hc (Classical.choose_spec hex)
    have hOneLeValSub : 1 ≤ y.order3 (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have hKValEq : X.K y = y.order3 (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, hyValEq, hKValEq, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (hyValEq ▸ hb.ramificationIndex y hx hK0)
    · have h0 : y.OrderAtLeast3 0 (X.x - algebraMap k K c') := by
        have := bounded_sub8 L y hx (ordGe_zero_algebraMap L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (residue_constant_unique L y X.x hc (Or.inr (by omega)))

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
