/- Reading edition
Shows that the coefficient expansion at a place with respect to a uniformizer z is
additive and multiplicative, via finite Laurent polynomial approximations in z and
vanishing-below estimates on Laurent series.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace LaurentExpansion3

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def laurentPolyEval2 {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def laurentPolySeries {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def VanishesBelow (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma laurentPolySeries_coeff {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (laurentPolySeries s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [laurentPolySeries, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma vanishesBelow_laurentPolySeries {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : VanishesBelow m (laurentPolySeries s e d) := by
  intro i hi
  rw [laurentPolySeries_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma vanishesBelow_mono {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : VanishesBelow n x) :
    VanishesBelow m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma vanishesBelow_add {n : ℤ} {x y : LaurentSeries k} (hx : VanishesBelow n x)
    (hy : VanishesBelow n y) : VanishesBelow n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma vanishesBelow_sub {n : ℤ} {x y : LaurentSeries k} (hx : VanishesBelow n x)
    (hy : VanishesBelow n y) : VanishesBelow n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma vanishesBelow_mul {m n : ℤ} {x y : LaurentSeries k} (hx : VanishesBelow m x)
    (hy : VanishesBelow n y) : VanishesBelow (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma eq_of_vanishesBelow_sub {x y : LaurentSeries k} (h : ∀ N, VanishesBelow N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma laurentPolySeries_mul {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentPolySeries s e d * laurentPolySeries t e' d' =
      laurentPolySeries (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [laurentPolySeries, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma laurentPolySeries_add {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentPolySeries s e d + laurentPolySeries t e' d' =
      laurentPolySeries (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [laurentPolySeries, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : Place5 k F)

section FieldScaling

private lemma order_zero10 : P.order3 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [Place5.order3, h0]

private lemma uniformizer_ne_zero5 {z : F} (hz : P.order3 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [order_zero10] at hz
  exact zero_ne_one hz

private lemma upperTail_mono {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.OrderAtLeast3 n a) : P.OrderAtLeast3 m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [IsCurveFunctionField k F]

private lemma order_one12 (hC : orderConstZero) : P.order3 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma order_zpow2 (hM : OrderMul) (hC : orderConstZero) {z : F} (hz : P.order3 z = 1) (n : ℤ) :
    P.order3 (z ^ n) = n := by
  have hValZ := uniformizer_ne_zero5 P hz
  have hValPow : ∀ m : ℕ, P.order3 (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using order_one12 P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hValZ) hValZ, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hValPow m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hValZ)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ hValZ) (pow_ne_zero _ hValZ)
    rw [h1, order_one12 P hC, hValPow] at h2
    omega

private lemma upperTail_mul (hM : OrderMul) {m n : ℤ} {a b : F} (ha : P.OrderAtLeast3 m a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases hbZero5 : b = 0
  · exact Or.inl (by simp [hbZero5])
  right
  rw [hM k F P a b a0 hbZero5]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left hbZero5
  omega

private lemma algebraMap_order_nonneg (hC : orderConstZero) (c : k) : P.OrderAtLeast3 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma upperTail_zpow (hM : OrderMul) (hC : orderConstZero) {z : F} (hz : P.order3 z = 1) (n : ℤ) :
    P.OrderAtLeast3 n (z ^ n) := by
  exact Or.inr (order_zpow2 P hM hC hz n).ge

private lemma upperTail_sum (hA : upperTailAdd) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.OrderAtLeast3 n (x j)) : P.OrderAtLeast3 n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.OrderAtLeast3 n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma laurentPolyEval_order_ge (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {z : F} (hz : P.order3 z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.OrderAtLeast3 m (laurentPolyEval2 z s e d) := by
  refine upperTail_sum P hA s _ fun j hj => ?_
  have := upperTail_mul P hM (algebraMap_order_nonneg P hC (d j)) (upperTail_zpow P hM hC hz (e j))
  rw [zero_add] at this
  exact upperTail_mono P (h j hj) this

private lemma exists_uniformizer_pow_factor (hM : OrderMul) (hC : orderConstZero) {z : F} (hz : P.order3 z = 1) {N : ℤ}
    {a : F} (ha : P.OrderAtLeast3 N a) : ∃ g, P.OrderAtLeast3 0 g ∧ a = z ^ N * g := by
  have hValZ := uniformizer_ne_zero5 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := upperTail_mul P hM (upperTail_zpow P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ hValZ, add_neg_cancel, zpow_zero, one_mul]

end FieldScaling

private lemma laurentPolyEval_mul {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    laurentPolyEval2 z s e d * laurentPolyEval2 z t e' d' =
      laurentPolyEval2 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [laurentPolyEval2, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma laurentPolyEval_add (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentPolyEval2 z s e d + laurentPolyEval2 z t e' d' =
      laurentPolyEval2 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [laurentPolyEval2, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma laurentExpansion_coeff (z f : F) (i : ℤ) : (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have h : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.order3 f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [Place5.laurentCoeff, not_le.1 hlt])
  unfold Place5.laurentExpansion
  simp only [h, ↓reduceDIte]

private lemma expansion_vanishesBelow_order (z f : F) : VanishesBelow (P.order3 f) (P.laurentExpansion z f) := by
  intro i hi
  rw [laurentExpansion_coeff]
  simp [Place5.laurentCoeff, hi]

variable [IsCurveFunctionField k F]

private lemma expansion_coeff_of_approx (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {z : F}
    (hz : P.order3 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.OrderAtLeast3 N (f - laurentPolyEval2 z s e d)) (i : ℤ) (hi : i < N) :
    P.laurentCoeff z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have hExpLe : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : laurentPolyEval2 z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [laurentPolyEval2, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (hExpLe j hj.1), hj.2⟩
  have hTail : P.OrderAtLeast3 N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine upperTail_sum P hA _ _ fun j hj => ?_
    have := upperTail_mul P hM (algebraMap_order_nonneg P hC (d j)) (upperTail_zpow P hM hC hz (e j))
    rw [zero_add] at this
    exact upperTail_mono P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, hgSpec⟩ := exists_uniformizer_pow_factor P hM hC hz (hA k F P N _ _ h hTail)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← hgSpec, hsplit]
    ring
  obtain ⟨hLow, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases hiLt8 : i < min N m0
  · rw [hLow i hiLt8, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := hExpLe j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 hiLt8, hi⟩)

private lemma expansion_sub_vanishesBelow (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {z : F} (hz : P.order3 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.OrderAtLeast3 N (f - laurentPolyEval2 z s e d)) :
    VanishesBelow N (P.laurentExpansion z f - laurentPolySeries s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, laurentExpansion_coeff, laurentPolySeries_coeff, expansion_coeff_of_approx P hU hM hA hC hz h i hi,
    sub_self]

private lemma expansion_laurentPolyEval (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {z : F}
    (hz : P.order3 z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.laurentExpansion z (laurentPolyEval2 z s e d) = laurentPolySeries s e d := by
  refine eq_of_vanishesBelow_sub fun N => expansion_sub_vanishesBelow P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma exists_laurentPoly_approx (hM : OrderMul) (hC : orderConstZero) (hV : subValUpperTailOne) {z : F} (hz : P.order3 z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.order3 f ≤ e j) ∧ P.OrderAtLeast3 N (f - laurentPolyEval2 z s e d) := by
  have hValZ := uniformizer_ne_zero5 P hz
  have key : ∀ n : ℕ, P.OrderAtLeast3 0 (P.normalizedTail z f n) ∧
      f - laurentPolyEval2 z (Finset.range n) (fun j => P.order3 f + j) (fun j => P.val (P.normalizedTail z f j)) =
        z ^ (P.order3 f + n) * P.normalizedTail z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.OrderAtLeast3 0 (f * z ^ (-P.order3 f))
        by_cases hfZero9 : f = 0
        · exact Or.inl (by simp [hfZero9])
        · have := upperTail_mul P hM (Or.inr le_rfl : P.OrderAtLeast3 (P.order3 f) f) (upperTail_zpow P hM hC hz (-P.order3 f))
          rwa [add_neg_cancel] at this
      · simp only [laurentPolyEval2, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.order3 f * (f * z ^ (-P.order3 f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ hValZ, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.OrderAtLeast3 0 ((P.normalizedTail z f n - algebraMap k F (P.val (P.normalizedTail z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := upperTail_mul P hM (hV k F P _ hr) (upperTail_zpow P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : laurentPolyEval2 z (Finset.range (n + 1)) (fun j => P.order3 f + j)
            (fun j => P.val (P.normalizedTail z f j)) =
            laurentPolyEval2 z (Finset.range n) (fun j => P.order3 f + j) (fun j => P.val (P.normalizedTail z f j)) +
              algebraMap k F (P.val (P.normalizedTail z f n)) * z ^ (P.order3 f + n) := by
          simp only [laurentPolyEval2, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.order3 f + ((n + 1 : ℕ) : ℤ)) *
          ((P.normalizedTail z f n - algebraMap k F (P.val (P.normalizedTail z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ hValZ]
        field_simp
  refine ⟨Finset.range (N - P.order3 f).toNat, fun j => P.order3 f + j, fun j => P.val (P.normalizedTail z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.order3 f).toNat
  rw [heq]
  have := upperTail_mul P hM (upperTail_zpow P hM hC hz (P.order3 f + (N - P.order3 f).toNat)) hr
  rw [add_zero] at this
  exact upperTail_mono P (by omega) this

private lemma expansion_add3 (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hV : subValUpperTailOne) {z : F} (hz : P.order3 z = 1) (f g : F) :
    P.laurentExpansion z (f + g) = P.laurentExpansion z f + P.laurentExpansion z g := by
  refine eq_of_vanishesBelow_sub fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := exists_laurentPoly_approx P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := exists_laurentPoly_approx P hM hC hV hz g N
  have hfg : P.OrderAtLeast3 N (f + g - laurentPolyEval2 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← laurentPolyEval_add]
    have := hA k F P N _ _ hf hg
    rwa [show f - laurentPolyEval2 z s e d + (g - laurentPolyEval2 z t e' d') =
      f + g - (laurentPolyEval2 z s e d + laurentPolyEval2 z t e' d') by ring] at this
  have h3 := expansion_sub_vanishesBelow P hU hM hA hC hz hfg
  rw [← laurentPolySeries_add] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentPolySeries s e d) (laurentPolySeries t e' d')]
  exact vanishesBelow_sub h3 (vanishesBelow_add (expansion_sub_vanishesBelow P hU hM hA hC hz hf)
    (expansion_sub_vanishesBelow P hU hM hA hC hz hg))

private lemma expansion_mul3 (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hV : subValUpperTailOne) {z : F} (hz : P.order3 z = 1) (f g : F) :
    P.laurentExpansion z (f * g) = P.laurentExpansion z f * P.laurentExpansion z g := by
  refine eq_of_vanishesBelow_sub fun N => ?_
  have hValZ := uniformizer_ne_zero5 P hz
  obtain ⟨s, e, d, hdSpec, hf⟩ := exists_laurentPoly_approx P hM hC hV hz f (N - min (P.order3 f) (P.order3 g))
  obtain ⟨t, e', d', -, hg⟩ := exists_laurentPoly_approx P hM hC hV hz g (N - min (P.order3 f) (P.order3 g))
  have hfg : P.OrderAtLeast3 N (f * g -
      laurentPolyEval2 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← laurentPolyEval_mul hValZ]
    have e1 := upperTail_mono P (show N ≤ N - min (P.order3 f) (P.order3 g) + P.order3 g by omega) (upperTail_mul P hM hf (Or.inr le_rfl : P.OrderAtLeast3 (P.order3 g) g))
    have e2 := upperTail_mono P (show N ≤ P.order3 f + (N - min (P.order3 f) (P.order3 g)) by omega) (upperTail_mul P hM (laurentPolyEval_order_ge P hM hA hC hz d hdSpec) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - laurentPolyEval2 z s e d) * g + laurentPolyEval2 z s e d * (g - laurentPolyEval2 z t e' d') =
      f * g - laurentPolyEval2 z s e d * laurentPolyEval2 z t e' d' by ring] at this
  have h3 := expansion_sub_vanishesBelow P hU hM hA hC hz hfg
  rw [← laurentPolySeries_mul] at h3
  have h1 := vanishesBelow_mono (show N ≤ N - min (P.order3 f) (P.order3 g) + P.order3 g by omega)
    (vanishesBelow_mul (expansion_sub_vanishesBelow P hU hM hA hC hz hf) (expansion_vanishesBelow_order P z g))
  have h2 := vanishesBelow_mono (show N ≤ P.order3 f + (N - min (P.order3 f) (P.order3 g)) by omega)
    (vanishesBelow_mul (vanishesBelow_laurentPolySeries d hdSpec) (expansion_sub_vanishesBelow P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentPolySeries s e d) (laurentPolySeries t e' d')]
  exact vanishesBelow_sub h3 (vanishesBelow_add h1 h2)

private lemma laurentExpansion_algebraMap (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {z : F} (hz : P.order3 z = 1) (c : k) :
    P.laurentExpansion z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := expansion_laurentPolyEval P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [laurentPolyEval2, laurentPolySeries, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma expansion_uniformizer2 (hU : laurentCoeffsOfExpansion) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {z : F} (hz : P.order3 z = 1) : P.laurentExpansion z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := expansion_laurentPolyEval P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [laurentPolyEval2, laurentPolySeries] using h

end LaurentExpansion3

open LaurentExpansion3 in
theorem laurent_embedding_step : LaurentEmbeddingStep := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.laurentExpansion z
            map_one' := ?_
            map_mul' := expansion_mul3 P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := expansion_add3 P hU hM hA hC hV hz
            commutes' := laurentExpansion_algebraMap P hU hM hA hC hz }, fun _ => rfl,
    expansion_uniformizer2 P hU hM hA hC hz⟩
  · simpa using laurentExpansion_algebraMap P hU hM hA hC hz 1
  · simpa using laurentExpansion_algebraMap P hU hM hA hC hz 0

end ArithmeticCore.ValuedFunctionFields
