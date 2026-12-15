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
    (hNonneg6 : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, hNonneg6, add_zero]

end laurent_derivative_chart_estimates

theorem laurent_derivative_chart_estimates : RegularityOfLocalGenerators := by
  intro G PowerOfTwoConstraints LocalAlgebraicChart productCompat F K _ _ _ _ hF3 j t m hz ht hm s
  have hExt2 : IsOneVariableFunctionField F K := hF3.1
  obtain ⟨P, hPData, hP⟩ := (G.hDegreeBound18 F K).2 j
  have hOver5 : Over F P := hPData.1
  obtain ⟨A, hA, hAAux⟩ : ∃ A : Subalgebra F K, IsAffineDedekindModel A ∧ (A : Set K) ⊆ P := by
    have cast_val_of_dvd := (G.hGeneratorData2 F K hExt2 t ht).1
    rcases cast_val_of_dvd.2.2 P hOver5 with h | h
    · exact ⟨_, cast_val_of_dvd.1, h⟩
    · exact ⟨_, cast_val_of_dvd.2.1, h⟩
  obtain ⟨z, hAnalyticAux, hZSpec11, hzMem3⟩ := productCompat F K hExt2 A P hA hAAux
  have hbij := (G.hExtension12 F K hExt2).2.2 z hZSpec11
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have hPowBound8 : ∀ c : K, power2 F m (c • KaehlerDifferential.D F K z) =
      c ^ m • power2 F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (PowerOfTwoConstraints F K hExt2 z m hZSpec11).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := LocalAlgebraicChart F K hF3 j z m ⟨π, hπ⟩ hZSpec11.1 hm
  have hPiMem8 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have heAux5 : e ∈ P := by
    have hmem : power2 F m (KaehlerDifferential.D F K π) ∈ pluriformsOn2 F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => hPiMem8, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, hPowBound8, hzMem3] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨hPiNeZero, hUniformizerOrder⟩ := laurent_derivative_chart_estimates.derivative_nonzero_order_zero (j π) hπ
  have hPiNeZero4 := (hch.2 π e).1 he.symm
  have hZero : (LaurentSeries.derivative F (j z)).order = 0 := by
    have hzBound : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      laurent_derivative_chart_estimates.derivative_order_nonneg _ ((hP z).2 (hAAux hAnalyticAux))
    have hElim2 : 0 ≤ (j e).order := (hP e).2 heAux5
    have hjProp : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hPiNeZero4
      exact hPiNeZero hPiNeZero4
    rw [hPiNeZero4, HahnSeries.order_mul hjProp hch.1] at hUniformizerOrder
    omega
  have hStable := (hch.2 t d).1 hd.symm
  have hLevelSet : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have hEvalEq6 : s • power2 F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • power2 F m (KaehlerDifferential.D F K z) := by
    rw [← hd, hPowBound8, smul_smul]
  have hSeriesSpec : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [hStable, map_mul, map_pow, mul_pow]
    ring
  rw [hLevelSet, hEvalEq6, hzMem3, laurent_derivative_chart_estimates.negative_coeff_zero_iff_order_nonneg, hSeriesSpec,
    laurent_derivative_chart_estimates.mul_order_nonneg_iff_of_order_zero _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, hZero, smul_zero]), hP]

end ArithmeticCore.SmoothCurveData
