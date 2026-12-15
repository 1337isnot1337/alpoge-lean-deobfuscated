/- Reading edition
Proves that differentiation preserves nonnegative Laurent order and that in characteristic
zero the derivative of a series of order one has order zero.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace laurent_derivative_chart_estimates

open scoped LaurentSeries

theorem negative_coeff_zero_iff_order_nonneg {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem coeff_derivative3 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem derivative_order_nonneg {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← negative_coeff_zero_iff_order_nonneg] at hf ⊢
  intro n hn
  rw [coeff_derivative3]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem derivative_nonzero_order_zero {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [coeff_derivative3]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp hfNe
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (derivative_order_nonneg f (by rw [hf]; norm_num))⟩

theorem mul_order_nonneg_iff_of_order_zero {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (hbOrderZero : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, hbOrderZero, add_zero]

end laurent_derivative_chart_estimates

theorem laurent_derivative_chart_estimates : RegularityOfLocalGenerators := by
  intro G hPowTwo hLocalChart hProdCongr F K _ _ _ _ hFData j t m hz ht hm s
  have hExt : IsOneVariableFunctionField F K := hFData.1
  obtain ⟨P, hPData, hP⟩ := (G.hDegreeBound18 F K).2 j
  have hOver : Over F P := hPData.1
  obtain ⟨A, hA, hASubset⟩ : ∃ A : Subalgebra F K, IsAffineDedekindModel A ∧ (A : Set K) ⊆ P := by
    have hGenProps := (G.hGeneratorData2 F K hExt t ht).1
    rcases hGenProps.2.2 P hOver with h | h
    · exact ⟨_, hGenProps.1, h⟩
    · exact ⟨_, hGenProps.2.1, h⟩
  obtain ⟨z, hZAnalytic, hZSpec, hzMem⟩ := hProdCongr F K hExt A P hA hASubset
  have hbij := (G.hExtension12 F K hExt).2.2 z hZSpec
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have hPowSmul : ∀ c : K, power2 F m (c • KaehlerDifferential.D F K z) =
      c ^ m • power2 F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (hPowTwo F K hExt z m hZSpec).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := hLocalChart F K hFData j z m ⟨π, hπ⟩ hZSpec.1 hm
  have hPiMem : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have heMem : e ∈ P := by
    have hmem : power2 F m (KaehlerDifferential.D F K π) ∈ pluriformsOn2 F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => hPiMem, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, hPowSmul, hzMem] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨hDerivNeZero, hOrderZero⟩ := laurent_derivative_chart_estimates.derivative_nonzero_order_zero (j π) hπ
  have hPiNeZero2 := (hch.2 π e).1 he.symm
  have hDerivOrderZero : (LaurentSeries.derivative F (j z)).order = 0 := by
    have hDerivOrderNonneg : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      laurent_derivative_chart_estimates.derivative_order_nonneg _ ((hP z).2 (hASubset hZAnalytic))
    have hOrderNonneg : 0 ≤ (j e).order := (hP e).2 heMem
    have hjeNeZero : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hPiNeZero2
      exact hDerivNeZero hPiNeZero2
    rw [hPiNeZero2, HahnSeries.order_mul hjeNeZero hch.1] at hOrderZero
    omega
  have hdNeZero := (hch.2 t d).1 hd.symm
  have hSetEq : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have hSmulPow : s • power2 F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • power2 F m (KaehlerDifferential.D F K z) := by
    rw [← hd, hPowSmul, smul_smul]
  have hLaurentEq : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [hdNeZero, map_mul, map_pow, mul_pow]
    ring
  rw [hSetEq, hSmulPow, hzMem, laurent_derivative_chart_estimates.negative_coeff_zero_iff_order_nonneg, hLaurentEq,
    laurent_derivative_chart_estimates.mul_order_nonneg_iff_of_order_zero _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, hDerivOrderZero, smul_zero]), hP]

end ArithmeticCore.SmoothCurveData
