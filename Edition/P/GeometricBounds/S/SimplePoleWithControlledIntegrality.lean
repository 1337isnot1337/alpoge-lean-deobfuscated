/- Reading edition
Uses a divisibility identity in Dedekind domains to construct an element of order −1 whose
product with a local parameter is integral over the parameter algebra.
-/

import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_complementary_divisibility {R : Type} [CommRing R] [IsDedekindDomain R] (a b : R) :
    ∃ u, b ∣ u * a ∧ a ∣ (1 - u) * b := by
  by_cases h0 : Ideal.span {a} ⊔ Ideal.span {b} = ⊥
  · obtain ⟨ha, hb⟩ := sup_eq_bot_iff.1 h0
    exact ⟨0, by simp, by simp [Ideal.span_singleton_eq_bot.1 hb]⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Ideal.span {a} ⊔ Ideal.span {b} := ⟨_, rfl⟩
  obtain ⟨J, hIndexJ⟩ := Ideal.dvd_iff_le.2 (hI.ge.trans' le_sup_left)
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 (hI.ge.trans' le_sup_right)
  have : J' ⊔ J = 1 := mul_left_cancel₀ (hI ▸ h0 : I ≠ ⊥) (by rw [Ideal.mul_sup, ← hIndexJ, ← hJ', mul_one, hI, sup_comm])
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 (this.ge (Ideal.one_eq_top.ge (Submodule.mem_top (x := 1))))
  refine ⟨u, Ideal.mem_span_singleton.1 ?_, Ideal.mem_span_singleton.1 ?_⟩
  · exact hJ' ▸ mul_comm a u ▸ Ideal.mul_mem_mul (hI.ge (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))) hu
  · exact hIndexJ ▸ eq_sub_of_add_eq' e ▸ mul_comm b w ▸
      Ideal.mul_mem_mul (hI.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))) hw

theorem exists_simple_pole_integral_mul [PerfectField k] (c : IntegralClosureProperties) (j : K →ₐ[k] k⸨X⸩) {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] (h : (j t).order = 1) : ∃ z : K, (j z).order = -1 ∧
      IsIntegral (Algebra.adjoin k {t}) (z * t) ∧ ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → t ∈ P →
        (∃ y ∈ P, (j y).order < 0) → z ∈ P := by
  obtain ⟨-, hD, hfr, -⟩ := c k K t ht inferInstance
  let v : AddValuation K (WithTop ℤ) := (HahnSeries.addVal ℤ k).comap (j : K →+* k⸨X⸩)
  have hWitness : ∀ f, f ≠ 0 → v f = ((j f).order : ℤ) := fun f hf =>
    (HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero j).2 hf)).symm
  have t0 : t ≠ 0 := by rintro rfl; simp at h
  have shiftedTeich : v t = 1 := by rw [hWitness t t0, h]; rfl
  obtain ⟨Q, hQ⟩ := exists_valuationSubring_order_nonneg j
  have hR : ∀ r : integralClosure (Algebra.adjoin k {t}) K, 0 ≤ v r := fun r =>
    HahnSeries.zero_le_orderTop_iff.2 ((hQ _).1 ((is_integral_iff_mem_valuation_subrings t _).1 r.2 Q
      (fun a => (hQ _).2 (order_map_algebra_map_eq_zero3 j a).ge) ((hQ _).2 (by omega))))
  let p : Ideal (integralClosure (Algebra.adjoin k {t}) K) :=
    { carrier := {r | 1 ≤ v r}
      add_mem' := v.map_le_add
      zero_mem' := by simp
      smul_mem' := fun r s hs => (v.map_mul r.1 s.1).ge.trans' (le_add_of_nonneg_of_le (hR r) hs) }
  let T : integralClosure (Algebra.adjoin k {t}) K :=
    ⟨t, isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))⟩
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem p).2 (show T ∈ p from shiftedTeich.ge))
  obtain ⟨e, he, f670928⟩ : ∃ e ∈ a, e ∉ p := by
    by_contra! H
    have : 1 + 1 ≤ v T.1 := Submodule.mul_induction_on (C := fun x => 1 + 1 ≤ v x.1)
      (ha.le (Ideal.mem_span_singleton_self T))
      (fun r hr s hs => (v.map_mul r.1 s.1).ge.trans' (add_le_add hr (H s hs))) fun _ _ => v.map_le_add
    exact absurd (this.trans shiftedTeich.le) (by decide)
  have e0 : e.1 ≠ 0 := fun e0 => f670928 (by rw [show e = 0 from Subtype.ext e0]; exact p.zero_mem)
  have h1 : (0 : ℤ) ≤ (j e).order := by exact_mod_cast hWitness _ e0 ▸ hR e
  have h2 : (j e).order < (1 : ℤ) := by exact_mod_cast hWitness _ e0 ▸ not_le.1 (show ¬ 1 ≤ v e.1 from f670928)
  refine ⟨e * t⁻¹, by rw [order_map_mul j e0 (inv_ne_zero t0), order_map_inv]; omega,
    by rw [inv_mul_cancel_right₀ t0]; exact e.2, fun P hk hP ⟨y, hy, hySpec⟩ => ?_⟩
  have hyPos : y ≠ 0 := by rintro rfl; simp at hySpec
  have key : ∀ r s : integralClosure (Algebra.adjoin k {t}) K, r * y = s → e * t⁻¹ * r ∈ P := fun r s hs => by
    have hr : r ∈ p := by
      rcases eq_or_ne r.1 0 with hrZeroCond | hrZeroCond
      · exact (show 1 ≤ v r.1 by simp [hrZeroCond])
      have := hR s
      rw [← hs, v.map_mul, hWitness _ hrZeroCond, hWitness _ hyPos] at this
      change 1 ≤ v r.1
      rw [hWitness _ hrZeroCond]
      norm_cast at this ⊢
      omega
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (ha.ge (Ideal.mul_mem_mul hr he))
    have : x.1 * t = r * e := congrArg Subtype.val hx
    rw [show e * t⁻¹ * r = x.1 by field_simp; linear_combination -this]
    exact (is_integral_iff_mem_valuation_subrings t _).1 x.2 P hk hP
  obtain ⟨b, hb, prodB, hi⟩ := hfr y
  obtain ⟨u, ⟨s, hs⟩, w, hw⟩ := exists_complementary_divisibility (R := integralClosure (Algebra.adjoin k {t}) K) ⟨_, hi⟩
    ⟨b, isIntegral_algebraMap (x := (⟨b, hb⟩ : Algebra.adjoin k {t}))⟩
  replace hs : u * (b * y) = b * s := congrArg Subtype.val hs
  replace hw : (1 - u) * b = b * y * w := congrArg Subtype.val hw
  have hw' : w * y = 1 - u.1 := mul_left_cancel₀ prodB (by linear_combination -hw)
  rw [show e * t⁻¹ = e * t⁻¹ * u + e * t⁻¹ * w * y by linear_combination (-e * t⁻¹) * hw']
  exact add_mem (key u s (mul_left_cancel₀ prodB (by linear_combination hs))) (mul_mem (key w (1 - u) hw') hy)

end ArithmeticCore.MilnorWood2.Field
