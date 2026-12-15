/- Reading edition
Establishes attainment of bounded order suprema on nonempty subsets, computes order loci
of sums of ideal powers, and bounds suprema under smooth pullback.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section StalkDomains

variable {X : Scheme.{u}}

theorem mem_upper_bounds_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bdd_above_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem order_at_le_order_sup (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (x : ↥X) :
    orderAt N x ≤ ((orderSup N : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hBNeTop : (B : ℕ∞) ≠ ⊤ := by simp
  have hNonzero : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact hBNeTop (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hNonzero
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y := ⟨x, hm.le⟩
  have hle : m ≤ orderSup N := le_csSup (bdd_above_of_order_bound N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem order_sup_le_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    orderSup N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (mem_upper_bounds_of_order_bound N hB)

theorem exists_order_at_eq_order_sup [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, orderAt N x = ((orderSup N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := bdd_above_of_order_bound N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have hMaxOrderEq : orderSup N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, ?_⟩
  rw [hMaxOrderEq]
  refine le_antisymm ?_ hx
  have hOrderLe7 : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hOrderLe7
    simp at hOrderLe7
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hnMemOrders : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hnMemOrders
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem order_locus_order_sup_nonempty [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    (orderLocus N (orderSup N)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_order_at_eq_order_sup N hB
  exact ⟨x, (mem_order_locus_iff N (orderSup N) x).mpr hx.ge⟩

theorem order_sup_eq_zero_of_is_empty [IsEmpty ↥X] (N : X.IdealSheafData) :
    orderSup N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem order_at_lt_of_order_sup_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : orderSup N < c) (x : ↥X) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((orderSup N : ℕ) : ℕ∞) := order_at_le_order_sup N hB x
  have h2 : ((orderSup N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem order_locus_empty_of_order_sup_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : orderSup N < c) :
    orderLocus N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ orderAt N x := (mem_order_locus_iff N c x).mp hx
    exact absurd h1 (not_le.mpr (order_at_lt_of_order_sup_lt N hB hc x))
  · intro hx
    exact hx.elim

theorem order_sup_lt_of_order_locus_empty (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : orderLocus N c = ∅) :
    orderSup N < c := by
  have key : orderSup N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ orderAt N x) := by
      intro hcon
      have hmem : x ∈ orderLocus N c := (mem_order_locus_iff N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end StalkDomains

section IdealOrder

variable {X : Scheme.{u}}

theorem mem_upper_bounds_on_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bdd_above_on_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem order_at_le_order_sup_on (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    orderAt N x ≤ ((orderSupOn N S : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hNonzero : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hNonzero
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ orderAt N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ orderSupOn N S := le_csSup (bdd_above_on_of_order_bound N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem order_sup_on_le_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    orderSupOn N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (mem_upper_bounds_on_of_order_bound N hB S)

theorem exists_order_at_eq_order_sup_on (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, orderAt N x = ((orderSupOn N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := bdd_above_on_of_order_bound N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have hMaxOrderEq : orderSupOn N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [hMaxOrderEq]
  refine le_antisymm ?_ hx
  have hOrderLe7 : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hOrderLe7
    simp at hOrderLe7
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hnMemOrders : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hnMemOrders
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem order_sup_on_empty (N : X.IdealSheafData) :
    orderSupOn N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem order_sup_on_lt_of_forall_lt (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, orderAt N x < (c : ℕ∞)) :
    orderSupOn N S < c := by
  have key : orderSupOn N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem order_at_lt_of_order_sup_on_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : orderSupOn N S < c) {x : ↥X} (hx : x ∈ S) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((orderSupOn N S : ℕ) : ℕ∞) :=
    order_at_le_order_sup_on N hB S hx
  have h2 : ((orderSupOn N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem order_sup_on_eq_zero_iff (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    orderSupOn N S = 0 ↔ ∀ x ∈ S, orderAt N x = 0 := by
  constructor
  · intro h x hx
    have h1 : orderAt N x ≤ ((orderSupOn N S : ℕ) : ℕ∞) :=
      order_at_le_order_sup_on N hB S hx
    rw [h] at h1
    have h2 : orderAt N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have hZeroUpperBound : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have hNCastZero : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast hNCastZero
      omega
    have key : orderSupOn N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ 0
      exact csSup_le' hZeroUpperBound
    omega

end IdealOrder

section Combination

variable {X : Scheme.{u}}

theorem order_locus_sup (A J : X.IdealSheafData) (c : ℕ) :
    orderLocus (A ⊔ J) c = orderLocus A c ∩ orderLocus J c := by
  ext x
  simp only [Set.mem_inter_iff, mem_order_locus_iff, order_at_sup, le_min_iff]

theorem order_at_sup_powers (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * orderAt N x) ((s : ℕ∞) * orderAt I x) := by
  rw [order_at_sup, order_at_pow k p, order_at_pow k p]

theorem order_locus_sup_powers (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    orderLocus (N ^ m ⊔ I ^ s) (m * s) = orderLocus N s ∩ orderLocus I m := by
  rw [order_locus_sup, order_locus_pow_mul k p N hm s, mul_comm m s,
    order_locus_pow_mul k p I hs m]

theorem order_at_sup_powers_le_mul (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ orderLocus I m, orderAt N x ≤ (s : ℕ∞)) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [order_at_sup_powers k p N I m s x]
  by_cases hx : x ∈ orderLocus I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : orderAt N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * orderAt N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : orderAt I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((mem_order_locus_iff I m x).mpr hc)))
    calc (s : ℕ∞) * orderAt I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem order_locus_sup_powers_empty_iff (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    orderLocus (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ orderLocus I m, orderAt N x < (s : ℕ∞) := by
  rw [order_locus_sup_powers k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ orderLocus N s ∩ orderLocus I m :=
      ⟨(mem_order_locus_iff N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((mem_order_locus_iff N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section ResolutionTheory

variable {X Y : Scheme.{u}}

theorem order_bound_smooth_pullback2 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (y : ↥Y) :
    orderAt (N.comap h) y ≤ (B : ℕ∞) := by
  rw [order_at_comap_smooth k p h N y]
  exact hB _

theorem order_sup_smooth_pullback_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    orderSup (N.comap h) ≤ orderSup N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) y} ≤ orderSup N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [order_at_comap_smooth k p h N y] at hy
  exact le_csSup (bdd_above_of_order_bound N hB) ⟨h.base y, hy⟩

theorem order_sup_on_locus_smooth_pullback_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (m : ℕ) :
    orderSupOn (N.comap h) (orderLocus (I.comap h) m)
      ≤ orderSupOn N (orderLocus I m) := by
  show sSup {n : ℕ | ∃ y ∈ orderLocus (I.comap h) m, (n : ℕ∞) ≤ orderAt (N.comap h) y}
      ≤ orderSupOn N (orderLocus I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : orderLocus (I.comap h) m = ⇑h.base ⁻¹' orderLocus I m := order_locus_comap_smooth k p h I m
  have hx : h.base y ∈ orderLocus I m := by
    rw [hcs] at hy
    exact hy
  have hOrderComap : orderAt (N.comap h) y = orderAt N (h.base y) := order_at_comap_smooth k p h N y
  rw [hOrderComap] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ orderLocus I m, (n : ℕ∞) ≤ orderAt N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (bdd_above_on_of_order_bound N hB (orderLocus I m)) hmem

theorem image_order_locus_smooth_pullback (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' orderLocus (N.comap h) c ⊆ orderLocus N c := by
  rw [order_locus_comap_smooth k p h N c]
  exact Set.image_preimage_subset _ _

theorem image_not_mem_of_pullback_sup_lt (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : orderSup (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ orderLocus N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, orderAt (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    order_bound_smooth_pullback2 k p h N hB z
  have h1 : (c : ℕ∞) ≤ orderAt N (h.base y) := (mem_order_locus_iff N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ orderAt (N.comap h) y := by
    rw [order_at_comap_smooth k p h N y]
    exact h1
  have h3 : c ≤ orderSup (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) z}
    exact le_csSup (bdd_above_of_order_bound (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end ResolutionTheory

end SchemeGeometry

end
