/- Reading edition
Characterizes nonnegative and positive orders of Laurent series by vanishing coefficients
and proves additivity of orders. Vanishing of a function at a point then matches positive
order of its Laurent expansion.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



section
open CategoryTheory AlgebraicGeometry
open scoped LaurentSeries

theorem order_nonneg_iff_coeff_neg_zero {F : Type} [Field F] (g : F⸨X⸩) :
    0 ≤ g.order ↔ ∀ n : ℤ, n < 0 → g.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hg : g ≠ 0 := by
      rintro rfl
      simp at hlt
    exact hg (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

theorem order_pos_iff_coeff_nonpos_zero {F : Type} [Field F] (g : F⸨X⸩) :
    (g = 0 ∨ 0 < g.order) ↔ ∀ n : ℤ, n ≤ 0 → g.coeff n = 0 := by
  constructor
  · rintro (rfl | h) n hn
    · simp
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h)
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      by_contra hle
      push Not at hle
      exact hg (HahnSeries.coeff_order_eq_zero.1 (h _ hle))

theorem vanishesAt_iff_local {X : Scheme.{0}} [IsIntegral X] (y : X) (f : X.functionField) :
    VanishesAt2 y f ↔ f ∈ localRing2 y ∧ (f = 0 ∨ f⁻¹ ∉ localRing2 y) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨RingHom.mem_range.2 ⟨a, rfl⟩, ?_⟩
    by_cases h0 : algebraMap _ X.functionField a = 0
    · exact Or.inl h0
    right
    intro hb
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 hb
    have hab : a * b ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right b _ ha
    have hu : IsUnit (1 - a * b) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b) with h | h
      · exact absurd h (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hab))
      · exact h
    have h1 : algebraMap _ X.functionField (1 - a * b) = 0 := by
      rw [map_sub, map_one, map_mul, hb, mul_inv_cancel₀ h0, sub_self]
    exact (hu.map (algebraMap _ X.functionField)).ne_zero h1
  · rintro ⟨hf, hinv⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hf
    refine ⟨a, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro ha
    rcases hinv with h0 | h
    · exact (ha.map (algebraMap _ X.functionField)).ne_zero h0
    · apply h
      refine RingHom.mem_range.2 ⟨(ha.unit⁻¹ : (X.presheaf.stalk y)ˣ).val, ?_⟩
      have e : algebraMap _ X.functionField a *
          algebraMap _ X.functionField (ha.unit⁻¹ : (X.presheaf.stalk y)ˣ).val = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      exact eq_inv_of_mul_eq_one_right e

variable {F : Type} [Field F] {C : SmoothCurveData F} {x : C.RationalPoint2} {j : C.field →ₐ[F] F⸨X⸩}

theorem vanishesAt_centre_iff_order_pos (hj : IsExpansion2 x j) (f : C.field) :
    VanishesAt2 x.centre2 f ↔ (j f = 0 ∨ 0 < (j f).order) := by
  rw [vanishesAt_iff_local, ← hj.2 f]
  by_cases hf : f = 0
  · subst hf
    simp
  have hVarMem : j f ≠ 0 := (map_ne_zero j).2 hf
  have hji : j f⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hf)
  have hmul : (j f).order + (j f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul_of_ne_zero (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hVarMem)
      (HahnSeries.leadingCoeff_ne_zero.2 hji)), ← map_mul, mul_inv_cancel₀ hf, map_one,
      HahnSeries.order_one]
  rw [← hj.2 f⁻¹]
  simp only [hf, hVarMem, false_or]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem coeff_algebraMap {F : Type} [Field F] (a : F) (n : ℤ) :
    (algebraMap F F⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem order_mul8 {F : Type} [Field F] {g h : F⸨X⸩} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).order = g.order + h.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hg) (HahnSeries.leadingCoeff_ne_zero.2 hh))

end

theorem laurent_expansion_properties : MassDataOfJacobian := by
  intro _ F _ C x j hj
  refine ⟨fun t => ?_, fun s a => ?_⟩
  · constructor
    · intro ht
      obtain ⟨t0, hPos12⟩ := hj.1
      have hNz2 : VanishesAt2 x.centre2 t0 := by
        rw [vanishesAt_centre_iff_order_pos hj]
        right
        rw [hPos12]
        norm_num
      obtain ⟨a, ha, rfl⟩ := (ht t0).1 hNz2
      have hvt : VanishesAt2 x.centre2 t := (ht t).2 ⟨1, one_mem _, (mul_one t).symm⟩
      rw [vanishesAt_centre_iff_order_pos hj] at hvt
      have ha' := (hj.2 a).2 ha
      rw [map_mul] at hPos12
      have hjAux : j t ≠ 0 := by
        intro h
        rw [h, zero_mul, HahnSeries.order_zero] at hPos12
        exact absurd hPos12 (by norm_num)
      have hajNe : j a ≠ 0 := by
        intro h
        rw [h, mul_zero, HahnSeries.order_zero] at hPos12
        exact absurd hPos12 (by norm_num)
      rw [order_mul8 hjAux hajNe] at hPos12
      rcases hvt with h | h
      · exact absurd h hjAux
      · omega
    · intro ht f
      rw [vanishesAt_centre_iff_order_pos hj]
      have hjAux : j t ≠ 0 := by
        intro h
        rw [h, HahnSeries.order_zero] at ht
        exact absurd ht (by norm_num)
      have hPos12 : t ≠ 0 := by
        rintro rfl
        exact hjAux (map_zero j)
      constructor
      · rintro (h | h)
        · refine ⟨0, zero_mem _, ?_⟩
          rw [mul_zero]
          exact (map_eq_zero j).1 h
        · have hVarMem : j f ≠ 0 := by
            intro h0
            rw [h0, HahnSeries.order_zero] at h
            exact lt_irrefl _ h
          have hf : f ≠ 0 := fun h0 => hVarMem (by rw [h0, map_zero])
          have hq : j (f / t) ≠ 0 := (map_ne_zero j).2 (div_ne_zero hf hPos12)
          have e : f = t * (f / t) := by field_simp
          have ho := congrArg (fun g => (j g).order) e
          simp only [map_mul] at ho
          rw [order_mul8 hjAux hq, ht] at ho
          exact ⟨f / t, (hj.2 _).1 (by omega), e⟩
      · rintro ⟨a, ha, rfl⟩
        by_cases ha0 : j a = 0
        · left
          rw [map_mul, ha0, mul_zero]
        · right
          have ha' := (hj.2 a).2 ha
          rw [map_mul, order_mul8 hjAux ha0, ht]
          omega
  · rw [vanishesAt_centre_iff_order_pos hj, order_pos_iff_coeff_nonpos_zero, order_nonneg_iff_coeff_neg_zero, map_sub, AlgHom.commutes]
    simp only [HahnSeries.coeff_sub, coeff_algebraMap]
    constructor
    · intro h
      refine ⟨fun n hn => ?_, ?_⟩
      · simpa [hn.ne] using h n hn.le
      · simpa [sub_eq_zero] using h 0 le_rfl
    · rintro ⟨h1, h2⟩ n hn
      rcases hn.lt_or_eq with hn | rfl
      · simp [hn.ne, h1 n hn]
      · simp [h2]

end ArithmeticCore.SmoothCurveData
