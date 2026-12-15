/- Reading edition
Builds a translation-index cocycle for a fixed-point-free order automorphism of a linear
order, and combines a planar sum inequality with reindexing to establish the ordered
kernel properties.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Finset

namespace ArithmeticCore.MilnorWood2.Order

private def orderSign {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma abs_order_sign_cycle_le {α : Type} [LinearOrder α] (a b c : α) :
    |orderSign a b + orderSign b c + orderSign c a| ≤ 1 := by
  unfold orderSign
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma sum_reindex_fiber {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma double_sum_reindex_fiber {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← sum_reindex_fiber ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := sum_reindex_fiber ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma order_sign_sum_eq_im {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, orderSign p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, orderSign p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold orderSign
    split_ifs <;> first | (exfalso; order) | ring
  have hImPart : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, hImPart, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma planar_bound_reindexed (hP : PolygonIsoperimetricInequality) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (hWitness : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, orderSign (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact hWitness
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have hReSum : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have hImSum : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, orderSign (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := double_sum_reindex_fiber ι orderSign (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [hReSum, hImSum]
    exact order_sign_sum_eq_im w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma planar_bound_ordered (hP : PolygonIsoperimetricInequality) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (hWitness : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, orderSign (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, orderSign (y i) (y j) = orderSign (ι i) (ι j) := by
    intro i j
    simp only [orderSign, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact planar_bound_reindexed hP ι v hWitness

section LargeImage

variable {T : Type} [LinearOrder T]

private def iterateZ (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma iterate_z_zero (z : T ≃o T) (t : T) : iterateZ z 0 t = t := by
  simp [iterateZ]

private lemma iterate_z_add (z : T ≃o T) (a b : ℤ) (t : T) :
    iterateZ z (a + b) t = iterateZ z a (iterateZ z b t) := by
  simp [iterateZ, zpow_add, Equiv.Perm.mul_apply]

private lemma iterate_z_one (z : T ≃o T) (t : T) : iterateZ z 1 t = z t := by
  simp [iterateZ]

private lemma iterate_z_nat (z : T ≃o T) (n : ℕ) (t : T) : iterateZ z n t = z^[n] t := by
  simp [iterateZ, zpow_natCast, Equiv.Perm.coe_pow]

private lemma iterate_z_le_iff (z : T ≃o T) (n : ℤ) (a b : T) :
    iterateZ z n a ≤ iterateZ z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [iterate_z_zero]
  | succ n ih =>
    rw [add_comm, iterate_z_add, iterate_z_add, iterate_z_one, iterate_z_one, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, iterateZ z (-(n : ℤ)) x = iterateZ z 1 (iterateZ z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← iterate_z_add]
      congr 1
      ring
    rw [← ih, key a, key b, iterate_z_one, iterate_z_one, z.le_iff_le]

private lemma iterate_z_lt_iff (z : T ≃o T) (n : ℤ) (a b : T) :
    iterateZ z n a < iterateZ z n b ↔ a < b := by
  simp only [lt_iff_not_ge, iterate_z_le_iff]

private lemma iterate_z_commute (z : T ≃o T) {g : T → T} (hComm20 : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (iterateZ z n t) = iterateZ z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [iterate_z_zero]
  | succ n ih => rw [add_comm, iterate_z_add, iterate_z_add, iterate_z_one, iterate_z_one, hComm20, ih]
  | pred n ih =>
    have key : ∀ x, iterateZ z (-(n : ℤ)) x = z (iterateZ z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← iterate_z_one, ← iterate_z_add]
      congr 1
      ring
    apply z.injective
    rw [← hComm20, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma lt_of_cofinal_iterates (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma iterate_z_strict_mono (s : T) : StrictMono fun n : ℤ => iterateZ z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, iterate_z_add, iterate_z_one]
  exact lt_of_cofinal_iterates z hz _

private lemma exists_iterate_bracket (s t : T) :
    ∃ n : ℤ, iterateZ z n s ≤ t ∧ t < iterateZ z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← iterate_z_nat] at hM hL
  have hLeT : iterateZ z (-(L : ℤ)) s ≤ t := by
    rw [← iterate_z_le_iff z L, ← iterate_z_add, add_neg_cancel, iterate_z_zero]
    exact hL.le
  have hbdd : ∀ n : ℤ, iterateZ z n s ≤ t → n ≤ M := fun n hn =>
    ((iterate_z_strict_mono z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, hLeT⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def translationIndex (s t : T) : ℤ := Classical.choose (exists_iterate_bracket z hz s t)

private lemma translation_index_spec (s t : T) :
    iterateZ z (translationIndex z hz s t) s ≤ t ∧ t < iterateZ z (translationIndex z hz s t + 1) s :=
  Classical.choose_spec (exists_iterate_bracket z hz s t)

private lemma translation_index_eq {s t : T} {n : ℤ} (h1 : iterateZ z n s ≤ t)
    (h2 : t < iterateZ z (n + 1) s) : translationIndex z hz s t = n := by
  obtain ⟨h3, h4⟩ := translation_index_spec z hz s t
  have hm := iterate_z_strict_mono z hz s
  have ha : n < translationIndex z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : translationIndex z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma translation_index_shift (s t : T) (a b : ℤ) :
    translationIndex z hz (iterateZ z a s) (iterateZ z b t) = translationIndex z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := translation_index_spec z hz s t
  apply translation_index_eq
  · rw [← iterate_z_add, show translationIndex z hz s t + b - a + a = b + translationIndex z hz s t by ring,
      iterate_z_add, iterate_z_le_iff]
    exact h1
  · rw [← iterate_z_add, show translationIndex z hz s t + b - a + 1 + a = b + (translationIndex z hz s t + 1)
      by ring, iterate_z_add, iterate_z_lt_iff]
    exact h2

private lemma translation_index_equivariant {g : T → T} (hg : StrictMono g) (hComm20 : ∀ t, g (z t) = z (g t))
    (s t : T) : translationIndex z hz (g s) (g t) = translationIndex z hz s t := by
  obtain ⟨h1, h2⟩ := translation_index_spec z hz s t
  apply translation_index_eq
  · rw [← iterate_z_commute z hComm20]
    exact hg.monotone h1
  · rw [← iterate_z_commute z hComm20]
    exact hg h2

private lemma translation_index_fundamental {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    translationIndex z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply translation_index_eq
    · rwa [iterate_z_zero]
    · rw [zero_add, iterate_z_one]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply translation_index_eq
    · rw [← iterate_z_le_iff z 1, ← iterate_z_add, add_neg_cancel, iterate_z_zero,
        iterate_z_one]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, iterate_z_zero]

private def symmetricIndex (s t : T) : ℝ := ((translationIndex z hz s t : ℝ) - translationIndex z hz t s) / 2

private def reduce (b t : T) : T := iterateZ z (-translationIndex z hz b t) t

private lemma reduce_mem_fundamental (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := translation_index_spec z hz b t
  have ht : iterateZ z (translationIndex z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← iterate_z_add, add_neg_cancel, iterate_z_zero]
  set n := translationIndex z hz b t
  rw [← ht, iterate_z_le_iff] at h1
  rw [← ht, iterate_z_add, iterate_z_lt_iff, iterate_z_one] at h2
  exact ⟨h1, h2⟩

private lemma symmetric_index_eq_reduce (b s t : T) : symmetricIndex z hz s t =
    orderSign (reduce z hz b s) (reduce z hz b t) / 2 + translationIndex z hz b t - translationIndex z hz b s := by
  have hs : s = iterateZ z (translationIndex z hz b s) (reduce z hz b s) := by
    rw [reduce, ← iterate_z_add, add_neg_cancel, iterate_z_zero]
  have ht : t = iterateZ z (translationIndex z hz b t) (reduce z hz b t) := by
    rw [reduce, ← iterate_z_add, add_neg_cancel, iterate_z_zero]
  have hst := translation_index_shift z hz (reduce z hz b s) (reduce z hz b t)
    (translationIndex z hz b s) (translationIndex z hz b t)
  have hReduce := translation_index_shift z hz (reduce z hz b t) (reduce z hz b s)
    (translationIndex z hz b t) (translationIndex z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at hReduce
  have h1 := translation_index_fundamental z hz (reduce_mem_fundamental z hz b s) (reduce_mem_fundamental z hz b t)
  have h2 := translation_index_fundamental z hz (reduce_mem_fundamental z hz b t) (reduce_mem_fundamental z hz b s)
  unfold symmetricIndex
  rw [hst, hReduce, h1, h2]
  unfold orderSign
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end LargeImage

theorem ordered_kernel_from_planar_bound : OrderedKernelFromPlanarBound := by
  intro hP T _ z hz
  refine ⟨symmetricIndex z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold symmetricIndex
    ring
  · unfold cyclicSum
    rw [symmetric_index_eq_reduce z hz r r s, symmetric_index_eq_reduce z hz r s t, symmetric_index_eq_reduce z hz r t r]
    have h := abs_order_sign_cycle_le (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show orderSign (reduce z hz r r) (reduce z hz r s) / 2 + translationIndex z hz r s -
        translationIndex z hz r r + (orderSign (reduce z hz r s) (reduce z hz r t) / 2 +
        translationIndex z hz r t - translationIndex z hz r s) + (orderSign (reduce z hz r t)
        (reduce z hz r r) / 2 + translationIndex z hz r r - translationIndex z hz r t) =
        (orderSign (reduce z hz r r) (reduce z hz r s) + orderSign (reduce z hz r s)
        (reduce z hz r t) + orderSign (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v hWitness
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, hWitness, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, hWitness, Complex.zero_im]
      have hc : ∀ i j, symmetricIndex z hz (x i) (x j) * (v i).re * (v j).im =
          orderSign (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((translationIndex z hz b (x j) : ℝ) * (v j).im) -
            (translationIndex z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [symmetric_index_eq_reduce z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((translationIndex z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (translationIndex z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := planar_bound_ordered hP (fun i => reduce z hz b (x i)) v hWitness
      linarith
  · unfold symmetricIndex
    have h1 := translation_index_shift z hz s t 0 1
    have h2 := translation_index_shift z hz t s 1 0
    simp only [iterate_z_zero, iterate_z_one] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg hComm20 s t
    unfold symmetricIndex
    rw [translation_index_equivariant z hz hg hComm20 s t, translation_index_equivariant z hz hg hComm20 t s]

end ArithmeticCore.MilnorWood2.Order
