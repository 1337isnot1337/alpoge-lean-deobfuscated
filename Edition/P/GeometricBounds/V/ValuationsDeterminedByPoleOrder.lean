/- Reading edition
Bounds valuations using pole orders and shows that a valuation ring containing the
constants but missing an algebra element consists exactly of elements of nonnegative
order.
-/

import P.GeometricBounds.I.IdealPoleDimensionFormula
import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2 Genus2.LaurentFiltrations
open Approximation3 (IsGenusGapAlgebra)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation A Γ} {f : A} {d : ℕ}

theorem exists_uniform_pole_valuation_bound (c : CellDecomposition) (h : IsGenusGapAlgebra g A) (hk : ∀ a : k, w (algebraMap k A a) ≤ 1) (hf : 1 < w f)
    (hd : f.1.order = -d) (d0 : 0 < d) : ∃ t : A, t ≠ 0 ∧ -((2 * g + 1) * d : ℕ) ≤ t.1.order ∧
      ∀ (n r : ℕ) (a : A), a.1.order = -n → n ≤ (2 * g + 1 + r) * d → w a ≤ w t * w f ^ r := by
  have hb : ∀ e : ℕ, ∃ b : A, b ≠ 0 ∧ -(e : ℤ) ≤ b.1.order ∧ ∀ a : A, a ≠ 0 → a.1.order = -e → b.1.order = -e := by
    intro e
    by_cases he : ∃ a : A, a ≠ 0 ∧ a.1.order = -e
    · obtain ⟨a, ha, he⟩ := he
      exact ⟨a, ha, he.ge, fun _ _ _ => he⟩
    · exact ⟨1, one_ne_zero, by simp, fun a ha h => (he ⟨a, ha, h⟩).elim⟩
  choose b hbNeZero10 hbBound7 be using hb
  obtain ⟨e, he, hm⟩ := (Finset.range ((2 * g + 1) * d + 1)).exists_max_image (fun e => w (b e)) (by simp)
  refine ⟨b e, hbNeZero10 e, le_trans (by have := Finset.mem_range.1 he; omega) (hbBound7 e), fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro r a ha hn
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  obtain ⟨x, x0, hOrder, hx⟩ : ∃ x : A, x ≠ 0 ∧ x.1.order = -n ∧ w x ≤ w (b e) * w f ^ r := by
    by_cases hn' : n ≤ (2 * g + 1) * d
    · exact ⟨b n, hbNeZero10 n, be n a a0 ha, (hm n (Finset.mem_range.2 (by omega))).trans
        (le_mul_of_one_le_right' (one_le_pow₀ hf.le))⟩
    · obtain rfl | r := r
      · exact (hn' hn).elim
      have hfNeZero3 : f ≠ 0 := by rintro rfl; simp at hf
      obtain ⟨n, rfl⟩ : ∃ m, n = m + d := ⟨n - d, (Nat.sub_add_cancel (by nlinarith)).symm⟩
      obtain ⟨y, hDiffNeZero, yo⟩ := exists_ne_zero_order_eq_neg c h (e := n) (by nlinarith)
      refine ⟨y * f, mul_ne_zero hDiffNeZero hfNeZero3, ?_, ?_⟩
      · rw [MulMemClass.coe_mul, HahnSeries.order_mul (by simpa using hDiffNeZero) (by simpa using hfNeZero3), yo, hd]; omega
      · rw [map_mul, pow_succ, ← mul_assoc]
        exact mul_le_mul_left (ih n (by omega) r y yo (by nlinarith)) _
  obtain ⟨u, hu⟩ := exists_smul_eq_or_order_sub_gt x0 (ha.trans hOrder.symm)
  have hSmulLe : w (u • x) ≤ w (b e) * w f ^ r := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (hk u)).trans hx
  rcases hu with hu | hu
  · rwa [hu]
  · have := h.1 _ (a - u • x).2
    rw [← sub_add_cancel a (u • x)]
    exact w.map_add_le (ih (-(a - u • x).1.order).toNat (by omega) r _ (by omega) (by omega)) hSmulLe

theorem valuation_pow_eq_of_pole_orders (c : CellDecomposition) (h : IsGenusGapAlgebra g A) (hk : ∀ a : k, w (algebraMap k A a) ≤ 1) (hf : 1 < w f)
    (hd : f.1.order = -d) (d0 : 0 < d) (hw : ∀ a ≠ 0, w a ≠ 0) {a : A} (a0 : a ≠ 0) {e : ℕ} (he : a.1.order = -e) :
    w a ^ d = w f ^ e := by
  obtain ⟨t, t0, ht, H⟩ := exists_uniform_pole_valuation_bound c h hk hf hd d0
  have hfNeZero3 : f ≠ 0 := by rintro rfl; simp at hf
  have om : ∀ x y : A, x ≠ 0 → y ≠ 0 → (x * y).1.order = x.1.order + y.1.order := fun x y hx hy =>
    HahnSeries.order_mul (by simpa using hx) (by simpa using hy)
  have op : ∀ (x : A) (n : ℕ), (x ^ n).1.order = n * x.1.order := fun x n => by
    rw [SubmonoidClass.coe_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have le : ∀ (m : ℕ) (x : A), x ≠ 0 → -(m * d : ℤ) ≤ x.1.order → w x ≤ w f ^ m := fun m x x0 hx => by
    have := h.1 _ (t * x).2
    have H := H (-(t * x).1.order).toNat m (t * x) (by omega) (by rw [om _ _ t0 x0, add_mul]; omega)
    rwa [map_mul, mul_le_mul_iff_right₀ (zero_lt_iff.2 (hw t t0))] at H
  obtain ⟨u, hu⟩ := exists_smul_eq_or_order_sub_gt (a := a ^ d) (pow_ne_zero e hfNeZero3) (by rw [op, op, he, hd]; ring)
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [a0] at hu
  have hu1 : w (u • f ^ e) = w f ^ e := by
    have h1 : w (algebraMap k A u) * w (algebraMap k A u⁻¹) = 1 := by rw [← map_mul, ← map_mul]; simp [u0]
    rw [Algebra.smul_def, map_mul, map_pow, eq_one_of_one_le_mul_left (hk _) (hk _) h1.ge, one_mul]
  rw [← map_pow, ← hu1, ← sub_add_cancel (a ^ d) (u • f ^ e)]
  refine w.map_add_eq_of_lt_right (hu1 ▸ lt_of_not_ge fun hy => ?_)
  have p : 0 < w f ^ e := pow_pos (zero_lt_one.trans hf) e
  have hDiffNeZero : a ^ d - u • f ^ e ≠ 0 := fun h0 => by rw [h0, map_zero] at hy; exact hy.not_gt p
  have ho := hu.resolve_left fun h0 => hDiffNeZero (sub_eq_zero.2 h0)
  have := le (e * d) (_ * f) (mul_ne_zero (pow_ne_zero d hDiffNeZero) hfNeZero3) (by
    rw [om _ _ (pow_ne_zero d hDiffNeZero) hfNeZero3, op, hd]; rw [op, he] at ho; rw [Nat.cast_mul]; nlinarith)
  rw [map_mul, map_pow, pow_mul] at this
  exact (lt_mul_of_one_lt_right (pow_pos p d) hf).not_ge ((mul_le_mul_left (pow_le_pow_left₀ p.le hy d) _).trans this)

end

theorem mem_valuation_iff_order_nonneg (c : CellDecomposition) (h : IsGenusGapAlgebra g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (P : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ P) {f : A}
    (hf : ι f ∉ P) (y : K) : y ∈ P ↔ 0 ≤ (j y).order := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  obtain ⟨d, hd⟩ : ∃ d : ℕ, f.1.order = -d := ⟨(-f.1.order).toNat, by have := h.1 _ f.2; omega⟩
  have d0 : 0 < d := Nat.pos_of_ne_zero fun d0 => by
    obtain ⟨u, hu | hu⟩ := exists_smul_eq_or_order_sub_gt (a := f) one_ne_zero (by simp [hd, d0])
    · exact hf (by rw [hu, ← Algebra.algebraMap_eq_smul_one, ι.commutes]; exact hk u)
    · have := h.1 _ (f - u • 1).2
      omega
  have hf1 : 1 < P.valuation (ι f) := lt_of_not_ge fun h => hf ((P.valuation_le_one_iff _).1 h)
  have H := @valuation_pow_eq_of_pole_orders k _ g A _ _ (P.valuation.comap (ι : A →+* K)) f d c h
    (fun a => (P.valuation_le_one_iff _).2 (by simpa using hk a)) hf1 hd d0
    fun a a0 => (map_ne_zero P.valuation).2 ((map_ne_zero_iff ι inj).2 a0)
  rcases eq_or_ne y 0 with rfl | hDiffNeZero
  · simp
  obtain ⟨a, b, hbNeZero10, hy⟩ := hK y
  have hIotaBNeZero : ι b ≠ 0 := (map_ne_zero_iff ι inj).2 hbNeZero10
  have a0 : a ≠ 0 := by rintro rfl; simp [hDiffNeZero, hIotaBNeZero] at hy
  have ha := h.1 _ a.2
  have hb := h.1 _ b.2
  have ho := order_map_mul j hDiffNeZero hIotaBNeZero
  rw [hy, hι, hι] at ho
  have Ha : P.valuation (ι a) ^ d = P.valuation (ι f) ^ _ := H a0 (e := (-a.1.order).toNat) (by omega)
  have hValPow : P.valuation (ι b) ^ d = P.valuation (ι f) ^ _ := H hbNeZero10 (e := (-b.1.order).toNat) (by omega)
  rw [← P.valuation_le_one_iff, ← mul_le_mul_iff_left₀ (zero_lt_iff.2 ((map_ne_zero P.valuation).2 hIotaBNeZero)), ← map_mul, hy,
    one_mul, ← pow_le_pow_iff_left₀ zero_le zero_le d0.ne', Ha, hValPow, pow_le_pow_iff_right₀ hf1]
  omega

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
