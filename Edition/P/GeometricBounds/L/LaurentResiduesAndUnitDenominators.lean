/- Reading edition
Defines the constant coefficient homomorphism on the Laurent valuation ring, constructs
fractions with nonvanishing denominator residue, and proves invariance properties under
leading coefficient scaling.
-/

import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coeff_zero_mul_of_order_nonneg {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;> simp [HahnSeries.coeff_eq_zero_of_lt_order h]

def orderValuationSubring (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K := (exists_valuationSubring_order_nonneg j).choose

theorem mem_orderRing_iff2 {j : K →ₐ[k] k⸨X⸩} {y : K} : y ∈ orderValuationSubring j ↔ 0 ≤ (j y).order :=
  (exists_valuationSubring_order_nonneg j).choose_spec y

def constantCoeffHom (j : K →ₐ[k] k⸨X⸩) : orderValuationSubring j →+* k where
  toFun y := (j y).coeff 0
  map_one' := by simp
  map_mul' a b := by simpa using coeff_zero_mul_of_order_nonneg (mem_orderRing_iff2.1 a.2) (mem_orderRing_iff2.1 b.2)
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem constantCoeffHom_apply (j : K →ₐ[k] k⸨X⸩) (y : orderValuationSubring j) : constantCoeffHom j y = (j y).coeff 0 := rfl

theorem algebraMap_mem_orderRing_and_coeff (j : K →ₐ[k] k⸨X⸩) (a : k) :
    algebraMap k K a ∈ orderValuationSubring j ∧ (j (algebraMap k K a)).coeff 0 = a :=
  ⟨mem_orderRing_iff2.2 (order_map_algebra_map_eq_zero3 j a).ge, by rw [j.commutes, algebraMap_eq_single_zero, HahnSeries.coeff_single_same]⟩

theorem order_pos_iff_ne_zero_and_coeff_zero {y : k⸨X⸩} (h : 0 ≤ y.order) : 0 < y.order ↔ y ≠ 0 ∧ y.coeff 0 = 0 :=
  ⟨fun h' => ⟨fun h0 => by simp [h0] at h', HahnSeries.coeff_eq_zero_of_lt_order h'⟩,
    fun h' => h.lt_of_ne fun h0 => h'.1 (HahnSeries.coeff_order_eq_zero.1 (h0 ▸ h'.2))⟩

theorem exists_fraction_with_unit_residue (j : K →ₐ[k] k⸨X⸩) (R : Subring K) {s u : K} (hR : ∀ f ∈ R, 0 ≤ (j f).order)
    (hRatioBound : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ y = a / b) (hs : 0 < (j s).order) (hu : u ∈ R)
    (hu0 : (j u).coeff 0 ≠ 0) (hDivEq2 : ∀ f ∈ R, (j f).coeff 0 = 0 → u * f / s ∈ R) {y : K} (hy : 0 ≤ (j y).order) :
    ∃ a ∈ R, ∃ b ∈ R, (j b).coeff 0 ≠ 0 ∧ y = a / b := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, R.zero_mem, 1, R.one_mem, by simp, by simp⟩
  obtain ⟨a, ha, b, hb, hNonneg6, hab⟩ := hRatioBound y
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hu1 : u ≠ 0 := fun h => by simp [h] at hu0
  have huo : (j u).order = 0 := (HahnSeries.order_le_of_coeff_ne_zero hu0).antisymm (hR u hu)
  induction hn : (j b).order.toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : (j b).coeff 0 = 0
    · have hpos := (order_pos_iff_ne_zero_and_coeff_zero (hR b hb)).2 ⟨(map_ne_zero j).2 hNonneg6, h⟩
      have ha' : (j a).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
        rw [← (eq_div_iff hNonneg6).1 hab, order_map_mul j hy0 hNonneg6]
        omega
      have hlt : (j (u * b / s)).order = (j b).order - (j s).order := by
        rw [div_eq_mul_inv, order_map_mul j (mul_ne_zero hu1 hNonneg6) (inv_ne_zero hs0), order_map_mul j hu1 hNonneg6,
          order_map_inv, huo, zero_add, sub_eq_add_neg]
      exact ih _ (by omega) _ (hDivEq2 a ha ha') _ (hDivEq2 b hb h) (div_ne_zero (mul_ne_zero hu1 hNonneg6) hs0)
        (by rw [hab]; field_simp) rfl
    · exact ⟨a, ha, b, hb, h, hab⟩

theorem order_eq_of_leading_scaled {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : IsLeadingScaledAuto μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem coeff_zero_eq_of_leading_scaled {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : IsLeadingScaledAuto μ Φ) {y : k⸨X⸩} (hy : 0 ≤ y.order) :
    (Φ y).coeff 0 = y.coeff 0 := by
  simpa using (h 0 y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le hy)).2

end ArithmeticCore.MilnorWood2.Field
