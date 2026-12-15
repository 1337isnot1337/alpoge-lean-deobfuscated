/- Reading edition
Proves uniform integral group laws from the generation bundle, using a derivation divisor
and a nodal reduction of the discriminant.
-/

import P.Arithmetic.G.GoodChartDataProperties

namespace ArithmeticCore.Pipeline
open coordinateData.V GoodChartData
open scoped Classical

theorem uniform_group_laws_of_generation (h : HypGeneration) : MarkedChartFamilyExistence := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := exists_derivation_divisor hd
  obtain ⟨_, ν, hν⟩ := exists_stable_model h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := exists_stable_nonvanishing h hW ν hν
  obtain ⟨f, η, H⟩ := exists_good_chart_data h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.translateWitt (combinedStageValue (2 • (principalDivisorOfFunction K f)⁻)) inferInstance
  have H' : ∀ b : Bool, GoodGeneratorData W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.inv2 h hW hd hC]
  choose s hs cast_val_of_dvd using fun b => (H' b).exists_finite_good_chart_cover h hW hd hC
  let Δ : ChartFamily K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, InSubringSpan W.toSubring Δ.e y ↔ y ∈ combinedStageValue (16 • (C + ∑ j, point2 (Q j))) ∧ ∀ V ∈ residualTranscendenceLocus W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.mul_mem_iff_mem_twice_pole_divisor, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, InSubringSpan W.toSubring Δ.e y ↔ y ∈ combinedStageValue (16 • (C + ∑ j, point2 (Q j))) ∧
      ∀ V ∈ residualTranscendenceLocus W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ residualTranscendenceLocus W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.translateWitt).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, valuation_eq_one_of_symmetric hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = hScaleBound10 W.toSubring (Δ.φ b) := fun b => (H' b).gen_div_eq_integral_closure h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ hScaleBound10 W.toSubring (Δ.φ b) := fun b i => (ring b).le (mem_gen_of_mem ⟨i, rfl⟩)
  have hRatioEq : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.translateWitt, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (gen_le_integral_closure_of_generator _ _ (mem_gen_of_mem rfl))⟩, int,
    fun b => integral_closure_top_le_gen_of_eq h hW (H' b).translateWitt (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.mul_mem_iff_mem_twice_pole_divisor x).2 hx, fun c => ⟨y / η, (H.mul_mem_iff_mem_twice_pole_divisor _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (mem_riemann_roch_iff_effective (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact cast_val_of_dvd b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).translateWitt).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, hRatioEq]
    exact exists_trace_coeff_matrix_unit_det h hW H.translateWitt (fun i => hRatioEq i ▸ int false i) red

end ArithmeticCore.Pipeline
