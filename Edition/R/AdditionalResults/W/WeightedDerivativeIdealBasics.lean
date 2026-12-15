/- Reading edition
Establishes basic properties of weighted derivative ideals and coefficient ideals,
including product bounds, finite supremum form, values at multiplicity one, triviality off
the order locus, and compatibility with smooth pullback.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

private theorem mul_le_mul_ideal {X : Scheme.{u}} {A B C D : X.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  have h : ∀ U : X.affineOpens, (A * C).ideal U ≤ (B * D).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mono (h1 U) (h2 U)
  exact h

private theorem pow_le_pow_of_le5 {X : Scheme.{u}} (I : X.IdealSheafData) {a b : ℕ}
    (h : b ≤ a) : I ^ a ≤ I ^ b := by
  have hU : ∀ U : X.affineOpens, (I ^ a).ideal U ≤ (I ^ b).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right h
  exact hU

private theorem list_prod_map_le {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ L : List ℕ, (∀ j ∈ L, f j ≤ g j) → (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil =>
      intro _
      exact le_rfl
  | cons a L ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul_ideal (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem list_range_one_prod {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) :
    ((List.range 1).map f).prod = f 0 := by
  have h : List.range 1 = [0] := rfl
  rw [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private def extendIndex2 (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) : ℕ :=
  if h : j < m then (t ⟨j, h⟩ : ℕ) else 0

private theorem extendIndex_of_lt (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) (hj : j < m) :
    extendIndex2 m s t j = (t ⟨j, hj⟩ : ℕ) :=
  dif_pos hj

private theorem weighted_sum_min_bound (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    s ≤ ∑ j ∈ Finset.range m, (m - j) * min (c j) s := by
  by_cases h : ∀ j ∈ Finset.range m, c j ≤ s
  · refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
    intro j hj
    rw [min_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hjs⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : 1 ≤ m - j := by omega
    have hsLeProd : s ≤ (m - j) * min (c j) s := by
      have hMinEqS : min (c j) s = s := min_eq_right (le_of_lt hjs)
      rw [hMinEqS]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (m - j) * s := Nat.mul_le_mul h1 (le_refl s)
    refine le_trans hsLeProd (Finset.single_le_sum
      (f := fun j : ℕ => (m - j) * min (c j) s) ?_ hj)
    intro i _
    exact Nat.zero_le _

theorem prod_derivIdeal_pow_le_weighted (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ c j)).prod ≤
      weightedDerivativeIdeal k p I m s := by
  rw [weighted_derivative_ideal_def]
  exact le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
    ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod) ⟨c, hc⟩

private theorem weightedDerivIdeal_eq_finite_iSup (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    weightedDerivativeIdeal k p I m s =
      ⨆ t : {t : Fin m → Fin (s + 1) //
          s ≤ ∑ j ∈ Finset.range m, (m - j) * extendIndex2 m s t j},
        ((List.range m).map
          (fun j => iteratedDerivIdealSheaf k p j I ^ extendIndex2 m s t.1 j)).prod := by
  rw [weighted_derivative_ideal_def]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨c, hc⟩
    have hex : ∀ j : ℕ, j < m →
        extendIndex2 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j
          = min (c j) s := fun j hj => extendIndex_of_lt m s _ j hj
    have hSumBound23 : s ≤ ∑ j ∈ Finset.range m, (m - j) *
        extendIndex2 m s (fun i : Fin m =>
          (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j := by
      refine le_trans (weighted_sum_min_bound m s c hc) (le_of_eq (Finset.sum_congr rfl ?_))
      intro j hj
      rw [hex j (Finset.mem_range.mp hj)]
    have hProdLe28 : ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ c j)).prod ≤
        ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^
          extendIndex2 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j)).prod := by
      refine list_prod_map_le _ _ (List.range m) fun j hj => ?_
      rw [hex j (List.mem_range.mp hj)]
      exact pow_le_pow_of_le5 _ (min_le_left _ _)
    exact le_iSup_of_le ⟨_, hSumBound23⟩ hProdLe28
  · rintro ⟨t, ht⟩
    exact le_iSup_of_le ⟨extendIndex2 m s t, ht⟩ le_rfl

theorem pow_le_self_of_one_le {X : Scheme.{u}} (I : X.IdealSheafData) {c : ℕ}
    (hc : 1 ≤ c) : I ^ c ≤ I := by
  have h : ∀ U : X.affineOpens, (I ^ c).ideal U ≤ I.ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (by omega)
  exact h

theorem weightedDerivIdeal_one_one (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    weightedDerivativeIdeal k p I 1 1 = I := by
  rw [weighted_derivative_ideal_def]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c 0 := by simpa using hc
    have key : ((List.range 1).map (fun j => iteratedDerivIdealSheaf k p j I ^ c j)).prod ≤ I := by
      rw [list_range_one_prod]
      exact pow_le_self_of_one_le I hc1
    exact key
  · have key : I ≤ ((List.range 1).map
        (fun j => iteratedDerivIdealSheaf k p j I ^ ((fun _ : ℕ => 1) j))).prod := by
      rw [list_range_one_prod]
      exact le_of_eq (pow_one I).symm
    exact le_trans key (le_iSup
      (fun c : {c : ℕ → ℕ // 1 ≤ ∑ j ∈ Finset.range 1, (1 - j) * c j} =>
        ((List.range 1).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod)
      ⟨fun _ => 1, by simp⟩)

theorem coefficientIdeal_one (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    coefficientIdeal k p I 1 = I := by
  rw [coefficient_ideal_def, coefficient_weight_one, weightedDerivIdeal_one_one]

theorem weightedDerivIdeal_eq_top_of_empty_locus (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (s : ℕ) (h : orderLocus I m = (∅ : Set X)) :
    weightedDerivativeIdeal k p I m s = ⊤ := by
  classical
  have hm1 : m - 1 + 1 = m := by omega
  have htop : iteratedDerivIdealSheaf k p (m - 1) I = ⊤ :=
    iterated_deriv_top_of_empty_locus k p I (m - 1) (by rw [hm1]; exact h)
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hSubEqOne : m - (m - 1) = 1 := by omega
  have heq : ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0)
      = (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) :=
    Finset.sum_eq_single (m - 1) (fun b _ hb => by rw [if_neg hb, mul_zero])
      (fun hb => absurd hmem hb)
  have h3 : (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) = s := by simp [hSubEqOne]
  have hsum : s ≤ ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0) :=
    (heq.trans h3).ge
  have hProdLe28 : ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^
      (if j = m - 1 then s else 0))).prod = ⊤ := by
    have h1 : ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^
        (if j = m - 1 then s else 0))).prod = 1 := by
      refine List.prod_eq_one ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      by_cases hj : j = m - 1
      · subst hj
        rw [htop, ← Scheme.IdealSheafData.one_eq_top, one_pow]
      · rw [if_neg hj, pow_zero]
    rw [h1, Scheme.IdealSheafData.one_eq_top]
  rw [weighted_derivative_ideal_def]
  exact top_le_iff.mp (le_trans (le_of_eq hProdLe28.symm)
    (le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod)
      ⟨fun j => if j = m - 1 then s else 0, hsum⟩))

theorem coefficientIdeal_eq_top_of_empty_locus (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (h : orderLocus I m = (∅ : Set X)) :
    coefficientIdeal k p I m = ⊤ := by
  rw [coefficient_ideal_def]
  exact weightedDerivIdeal_eq_top_of_empty_locus k p I hm (coefficientWeight2 m) h

theorem weightedDerivIdeal_comap_smooth (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m s : ℕ) :
    weightedDerivativeIdeal k (h ≫ p) (I.comap h) m s = (weightedDerivativeIdeal k p I m s).comap h := by
  rw [weightedDerivIdeal_eq_finite_iSup k (h ≫ p) (I.comap h) m s, weightedDerivIdeal_eq_finite_iSup k p I m s,
    Scheme.IdealSheafData.comap_iSup]
  refine iSup_congr fun t => ?_
  have hDerivPowEq : (fun j : ℕ =>
        iteratedDerivIdealSheaf k (h ≫ p) j (I.comap h) ^ extendIndex2 m s t.1 j)
      = (fun J : X.IdealSheafData => J.comap h) ∘
        (fun j : ℕ => iteratedDerivIdealSheaf k p j I ^ extendIndex2 m s t.1 j) := by
    funext j
    show iteratedDerivIdealSheaf k (h ≫ p) j (I.comap h) ^ extendIndex2 m s t.1 j
        = (iteratedDerivIdealSheaf k p j I ^ extendIndex2 m s t.1 j).comap h
    rw [iterated_deriv_ideal_sheaf_smooth_comap k p h j I, Scheme.IdealSheafData.comap_pow]
  rw [Scheme.IdealSheafData.comap_list_prod, List.map_map]
  exact congrArg List.prod
    (congrArg (fun F : ℕ → Y.IdealSheafData => List.map F (List.range m)) hDerivPowEq)

theorem coefficientIdeal_comap_smooth (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m : ℕ) :
    coefficientIdeal k (h ≫ p) (I.comap h) m = (coefficientIdeal k p I m).comap h := by
  rw [coefficient_ideal_def, coefficient_ideal_def]
  exact weightedDerivIdeal_comap_smooth k p h I m (coefficientWeight2 m)

end SchemeGeometry
