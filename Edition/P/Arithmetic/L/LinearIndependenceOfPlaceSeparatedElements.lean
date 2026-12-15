/- Reading edition
Shows that elements with distinct prescribed orders at places, small elsewhere, are
linearly independent over k(x), by comparing polynomial coefficients through valuation
estimates and approximation.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem order_add_of_upperTail (hM : OrderMul) (hA : upperTailAdd) (P : Place5 k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.order3 u = m) (hw : P.OrderAtLeast3 (m + 1) w) :
    u + w ≠ 0 ∧ P.order3 (u + w) = m := by
  have key : ¬ P.OrderAtLeast3 (m + 1) (u + w) := by
    intro h
    have h2 : P.OrderAtLeast3 (m + 1) (u + w - w) := P.bounded_sub8 hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have hNonzero : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨hNonzero, ?_⟩
  have hAddValGe : P.OrderAtLeast3 m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.bounded_mono232 (by omega) hw)
  have h1 := (P.upperTail_iff_of_ne_zero hNonzero).mp hAddValGe
  have h3 : ¬ (m + 1 ≤ P.order3 (u + w)) := fun h => key (Or.inr h)
  omega

private theorem order_at_least_zero_pow (hM : OrderMul) (hC : orderConstZero) (P : Place5 k F) {t : F}
    (ht : P.OrderAtLeast3 0 t) (n : ℕ) : P.OrderAtLeast3 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.ordGe_zero_algebraMap hC 1
  | succ n ih => simpa [pow_succ] using P.bounded_mul67 hM ih ht

private theorem upperTail_zero_aeval (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (P : Place5 k F) {x : F}
    (hx : P.OrderAtLeast3 0 x) (q : k[X]) : P.OrderAtLeast3 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (order_at_least_zero_pow hM hC P hx n)

omit [IsCurveFunctionField k F] in
private theorem aeval_eq_coeff_zero_add_mul_divX (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem coeff_zero_eq_zero_of_relation (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → Place5 k F) (a : ι → ℕ) (N : Place5 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).OrderAtLeast3 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hSecondJoint3 : ∀ i, (pl i).order3 (e i) = a i)
    (hUpperTail12 : ∀ i j, pl j ≠ pl i → (pl i).OrderAtLeast3 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra hiBound3
  obtain ⟨i, hi, hiMin⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [hiBound3]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hiMin
  obtain ⟨coeff5, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.OrderAtLeast3 0 x := P.bounded_mono232 (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.OrderAtLeast3 0 (aeval x q) := upperTail_zero_aeval hM hA hC P hx0
  have hEraseValGe : ∀ j ∈ Finset.univ.erase i, P.OrderAtLeast3 (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases hPlEq : pl j = P
    · have heValNonneg : P.OrderAtLeast3 0 (e j) := by
        rw [← hPlEq]; exact Or.inr (by rw [hSecondJoint3 j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.OrderAtLeast3 (N P) (aeval x (p j)) := by
          rw [aeval_eq_coeff_zero_add_mul_divX, hcj, map_zero, zero_add]
          simpa using P.bounded_mul67 hM (hx i) (hreg (p j).divX)
        have h' : P.OrderAtLeast3 (N P) (aeval x (p j) * e j) := by simpa using P.bounded_mul67 hM hxq heValNonneg
        exact P.bounded_mono232 (by omega) h'
      · have hle : a i ≤ a j := hiMin j ⟨hPlEq.trans coeff5, hcj⟩
        have hNonzero : a j ≠ a i := fun h => hji (hinj i j hPlEq h)
        have heValGe : P.OrderAtLeast3 (a j) (e j) := by rw [← hPlEq]; exact Or.inr (hSecondJoint3 j).ge
        have h' : P.OrderAtLeast3 (a j) (aeval x (p j) * e j) := by simpa using P.bounded_mul67 hM (hreg (p j)) heValGe
        exact P.bounded_mono232 (by omega) h'
    · have h' : P.OrderAtLeast3 (N P) (aeval x (p j) * e j) := by
        simpa using P.bounded_mul67 hM (hreg (p j)) (hUpperTail12 i j hPlEq)
      exact P.bounded_mono232 (by omega) h'
  have hsum := P.bounded_sum27 hA (Finset.univ.erase i) (m + 1) _ hEraseValGe
  have hDivXValGe : P.OrderAtLeast3 (N P) (x * aeval x (p i).divX) := by
    simpa using P.bounded_mul67 hM (hx i) (hreg (p i).divX)
  have hx1 : P.OrderAtLeast3 1 (x * aeval x (p i).divX) := P.bounded_mono232 (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) hDivXValGe
  obtain ⟨hAevalNeZero, hqBound9⟩ := order_add_of_upperTail hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← aeval_eq_coeff_zero_add_mul_divX] at hAevalNeZero hqBound9
  have hTermValEq : P.order3 (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ hAevalNeZero (he i), hqBound9, hSecondJoint3 i, zero_add]
  obtain ⟨hNonzero, -⟩ := order_add_of_upperTail hM hA P (mul_ne_zero hAevalNeZero (he i)) hTermValEq hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact hNonzero (hsplit.trans hp)

private theorem coeff_eq_zero_of_aeval_relation (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → Place5 k F) (a : ι → ℕ) (N : Place5 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).OrderAtLeast3 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hSecondJoint3 : ∀ i, (pl i).order3 (e i) = a i)
    (hUpperTail12 : ∀ i j, pl j ≠ pl i → (pl i).OrderAtLeast3 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact coeff_zero_eq_zero_of_relation hM hA hC pl a N e hx ha he hSecondJoint3 hUpperTail12 hinj
  | succ n ih =>
    intro p hp i
    have h0 := coeff_zero_eq_zero_of_relation hM hA hC pl a N e hx ha he hSecondJoint3 hUpperTail12 hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [aeval_eq_coeff_zero_add_mul_divX, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem linear_independent_over_adjoin_of_orders (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → Place5 k F) (a : ι → ℕ) (N : Place5 k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).OrderAtLeast3 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hSecondJoint3 : ∀ i, (pl i).order3 (e i) = a i)
    (hUpperTail12 : ∀ i j, pl j ≠ pl i → (pl i).OrderAtLeast3 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have hProdEqZero : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using coeff_eq_zero_of_aeval_relation hM hA hC hx0 pl a N e hx ha he hSecondJoint3 hUpperTail12 hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, hProdEqZero, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem exists_same_order_small_elsewhere (hW : weakApproximation) (hM : OrderMul) (hA : upperTailAdd)
    (T : Finset (Place5 k F)) (P : Place5 k F) (hP : P ∈ T) (N : Place5 k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.order3 f = P.order3 u ∧ ∀ Q ∈ T, Q ≠ P → Q.OrderAtLeast3 (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.order3 u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨hNonzero, hSecondJoint3⟩ := order_add_of_upperTail hM hA P hu rfl hfP
  rw [add_sub_cancel] at hNonzero hSecondJoint3
  refine ⟨f, hNonzero, hSecondJoint3, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem finite_degree_bound_from_independence : ZeroDegreeBoundStep := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.order3 x
  have hT : ∀ P ∈ T, 0 < P.order3 x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.order3 st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.order3 st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.OrderAtLeast3 (Q.order3 x) st.1 ∧ Q.OrderAtLeast3 (Q.order3 x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, hsOther⟩ :=
      exists_same_order_small_elsewhere hW hM hA T P.1 P.2 (fun Q => Q.order3 x) (one_ne_zero (α := F))
    obtain ⟨t, hUpperTailZero, htP, htOther⟩ :=
      exists_same_order_small_elsewhere hW hM hA T P.1 P.2 (fun Q => Q.order3 x) (P.1.uniformizer_ne_zero4 hP)
    refine ⟨(s, t), hs0, ?_, hUpperTailZero, ?_, fun Q hQ hQP => ⟨hsOther Q hQ hQP, htOther Q hQ hQP⟩⟩
    · rw [hsP, P.1.order_one13 hM]
    · rw [htP, P.1.order_uniformizer hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.order3 x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine linear_independent_over_adjoin_of_orders hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.order3 x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j hPlEq ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.order3 (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.order_pow18 hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have hUpperTailZero : i.1.1.OrderAtLeast3 0 (st j.1).2 := i.1.1.bounded_mono232 (hT _ i.1.2).le ht
      simpa using i.1.1.bounded_mul67 hM hs (order_at_least_zero_pow hM hC i.1.1 hUpperTailZero (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at hPlEq ha
      subst hPlEq
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have hCardEqSum : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.order3 x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.order3 x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← hCardEqSum]
  exact_mod_cast hcard

end ArithmeticCore.ValuedFunctionFields
