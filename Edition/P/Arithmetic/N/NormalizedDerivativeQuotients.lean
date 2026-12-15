/- Reading edition
Constructs normalized data preserving the component set and extends integrality of
quotients by sixteenth powers of derivatives to components containing the chosen function.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.C.ChartIntegralClosureAndCoefficientTests
import P.Arithmetic.G.GoodChartDataConstruction

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing GoodChartData ChartIntegrality
open scoped Classical
namespace NormalizedDerivativeQuotients
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → Place2 K L}
  {d : Derivation K L L} {C : Divisor3 K L} {f η divisor3 : L}
  [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypGeneration) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem exists_normalized_level_same_cover (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (ν : MarkedReductionData W f Q) (hν : ν.IsStable2) (ht : ν.HasSimpleMarkedFibersAndDivisor) :
    ∃ f' η, residualTranscendenceLocus W f' = residualTranscendenceLocus W f ∧ GoodGeneratorData W Q d C f' η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.toImportedCharts K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ residualTranscendenceLocus W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.formally_smooth_special_fiber V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.sublatticeExtend K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, hClosure⟩ := (h.closure K L W hW f ν.tr).2.1
  have hEtaNeZero : η ≠ 0 := fun z => by simpa [z] using (hV V₀ hClosure).1
  have d0 := derivation_ne_zero_of_transcendental3 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [hEtaNeZero, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.componentBranchCount V ≤ ν.formally_smooth_special_fiber V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (stage_values_congr e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, principal_divisor_mul (mul_ne_zero hEtaNeZero hEtaNeZero) (pow_ne_zero _ d0), principal_divisor_mul hEtaNeZero hEtaNeZero, ← zpow_natCast, principal_divisor_zpow]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_derivation_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem deriv_quotient_mem_of_function_mem (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (H : GoodGeneratorData W Q d C f divisor3) (hη : η ∈ combinedStageValue (16 • (C + ∑ j, point2 (Q j))))
    (hV : ∀ V ∈ residualTranscendenceLocus W f, ∀ t, HasTranscendentalResidue K V.V t → η / d t ^ 16 ∈ V.V) (V : ResidualTranscendentalValuation L W) (hf : f ∈ V.V) {t : L}
    (ht : HasTranscendentalResidue K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : HasTranscendentalResidue K V.V f
  · exact hV V c t ht
  obtain ⟨ν, components2, -⟩ := H.components2
  have ord : ∀ P : Place2 K L, P.1 f ≤ 1 → P.ord2 divisor3 = -(16 • (C + ∑ j, point2 (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, principal_divisor_apply, Finsupp.smul_apply 2, show (principalDivisorOfFunction K f)⁻ P = (principalDivisorOfFunction K f P)⁻ from rfl, principal_divisor_apply,
      negPart_eq_zero.2 ((P.order_nonneg_iff_valuation_le_one2 f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.toImportedCharts K L W hW f m Q ν components2 d C hd hC).2.2 16 divisor3 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (derivation_ne_zero_of_transcendental3 hd ν.tr)
  have q : η / divisor3 ∈ V.V := mem_valuation_subring_of_mem_closure V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.v_eq_sum_V H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := log_div_mem_of_log_deriv_div_mem g (h.transfer19 K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, hDenNe⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ hDenNe] at this

end NormalizedDerivativeQuotients
open NormalizedDerivativeQuotients

theorem derivative_bound_holds (h : WithCoordDual) : CurveHeightHypotheses.DerivativeQuotientIntegrality := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : HypGeneration := h.toHypGeneration
  obtain ⟨φ, divisor3, e, H⟩ := exists_normalized_level_same_cover g hW hd hC ν hs ht
  have hV' : ∀ V ∈ residualTranscendenceLocus W φ, ∀ t, HasTranscendentalResidue K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (valuation_derivation_ratio_eq_one g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (derivation_ne_zero_of_transcendental3 hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact deriv_quotient_mem_of_function_mem g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.components2
    exact deriv_quotient_mem_of_function_mem g hW hd hC (H.inv2 g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end ArithmeticCore.Pipeline.CurveHeightHypotheses
