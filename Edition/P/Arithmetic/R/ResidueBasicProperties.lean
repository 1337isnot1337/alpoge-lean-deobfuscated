/- Reading edition
Proves additivity and k-linearity of Laurent coefficients at a place and uses them to show
the residue map is linear and vanishes on sufficiently regular functions.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma expansion_coeff_eq (P : Place5 k F) (z f : F) (i : ℤ) :
    (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have hsupp : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.order3 f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [Place5.laurentCoeff, lt_of_not_ge hlt])
  simp only [Place5.laurentExpansion, hsupp, ↓reduceDIte]

private lemma order_one10 (hC : orderConstZero) [IsCurveFunctionField k F] (P : Place5 k F) : P.order3 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma order_inv9 (hM : OrderMul) (hC : orderConstZero) [IsCurveFunctionField k F] (P : Place5 k F) {a : F}
    (ha : a ≠ 0) : P.order3 a⁻¹ = -P.order3 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one10 hC] at h
  omega

private lemma order_neg9 (hM : OrderMul) (hC : orderConstZero) [IsCurveFunctionField k F] (P : Place5 k F) {a : F}
    (ha : a ≠ 0) : P.order3 (-a) = P.order3 a := by
  have h1 : P.order3 (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma val_eq_of_sub_order_at_least_one (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) [IsCurveFunctionField k F] (P : Place5 k F)
    {a : F} {c : k} (h : P.OrderAtLeast3 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have hValEqChoose : P.val a = Classical.choose hex := by simp only [Place5.val, hex, ↓reduceDIte]
  rw [hValEqChoose]
  set c' := Classical.choose hex
  have hneg : P.OrderAtLeast3 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [order_neg9 hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra hNonzero
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm hNonzero)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma order_uniformizer2 (hP : existsUniformizer) [IsCurveFunctionField k F] (P : Place5 k F) : P.order3 P.uniformizer5 = 1 := by
  have hex := hP k F P
  simp only [Place5.uniformizer5, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma expansionCoeff_linear (hE : laurentEmbedding) [IsCurveFunctionField k F] (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g ∧
      P.laurentCoeff z i (algebraMap k F c * f) = c * P.laurentCoeff z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← expansion_coeff_eq, ← expansion_coeff_eq, ← expansion_coeff_eq, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← expansion_coeff_eq, ← expansion_coeff_eq, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma laurent_coeff_zero3 (hE : laurentEmbedding) [IsCurveFunctionField k F] (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (i : ℤ) : P.laurentCoeff z i 0 = 0 := by
  have h := (expansionCoeff_linear hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma ne_zero_of_order_one2 (hE : laurentEmbedding) [IsCurveFunctionField k F] (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem residue_basic_properties : ResidueBasicPropertiesStep := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := order_uniformizer2 hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.residue4, add_div]
      exact (expansionCoeff_linear hE P hz _ _ _ 0).1
    · simp only [Frame.residue4, mul_div_assoc]
      exact (expansionCoeff_linear hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := order_uniformizer2 hP P
    simp only [Frame.residue4]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.uniformizer5 = 0
    · rw [hg]; exact laurent_coeff_zero3 hE P hz _
    · have hfNe29 : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.uniformizer5 ≠ 0 := fun h => hg (by rw [h, div_zero])
      have hValDiv4 : P.order3 (f / Φ.D P.uniformizer5) = P.order3 f - P.order3 (Φ.D P.uniformizer5) := by
        rw [div_eq_mul_inv, hM k F P _ _ hfNe29 (inv_ne_zero hD0), order_inv9 hM hC P hD0]; ring
      have hle : P.order3 (Φ.D P.uniformizer5) ≤ P.order3 f := hf.resolve_left hfNe29
      simp only [Place5.laurentCoeff]
      simp [show (-1 : ℤ) < P.order3 (f / Φ.D P.uniformizer5) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have hOrderOne := order_uniformizer2 hP P
    have hZNeZero := ne_zero_of_order_one2 hE P hz
    have hres : Φ.residue4 P f = P.laurentCoeff z (-1) (f / Φ.D z) := hR k F Φ P _ _ f hOrderOne hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with hgDef
    by_cases hg : g = 0
    · rw [hg, laurent_coeff_zero3 hE P hz, zero_mul]
      exact (val_eq_of_sub_order_at_least_one hM hA hC P (c := 0) (by left; simp)).symm
    · have hfNe29 : f ≠ 0 := fun h => hg (by rw [hgDef, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [hgDef, h, div_zero])
      have hValDiv4 : P.order3 g = P.order3 f - P.order3 (Φ.D z) := by
        rw [hgDef, div_eq_mul_inv, hM k F P _ _ hfNe29 (inv_ne_zero hD0), order_inv9 hM hC P hD0]; ring
      have hle : P.order3 (Φ.D z) - 1 ≤ P.order3 f := hf.resolve_left hfNe29
      have hMulRegular : P.OrderAtLeast3 0 (g * z) := by
        right; rw [hM k F P _ _ hg hZNeZero, hz]; omega
      set c := P.val (g * z) with hcEq
      have h1 := hV k F P _ hMulRegular
      rw [← hcEq] at h1
      have hQuotientRegular : P.OrderAtLeast3 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero hZNeZero), order_inv9 hM hC P hZNeZero, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz hQuotientRegular (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end ArithmeticCore.ValuedFunctionFields
