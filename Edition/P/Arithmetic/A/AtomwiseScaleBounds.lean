/- Reading edition
Shows that a section with bounded poles admits, at each place, a nonzero scale satisfying
the size predicate that controls it, feeding a later height bound at fixed dimension.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V WithZero SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5
open scoped Classical

namespace AtomwiseScaleBounds
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem div_mem_regularSubalgebra (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem exists_power_series_correction (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem exists_scale_pole_bound [IsAlgClosed K] [hasGraphSizeBound K L] {Φ : WeilFamily2} {d : Derivation K L L} {S : DifferentialWeilData Φ d} {m : ℕ}
    {y : Fin m → Place2 K L} (hy : Function.Injective y) (low : IsRatioIntegralEverywhere S y) (d0 : d ≠ 0) {C : Divisor3 K L} (hC : IsDerivationDivisor d C)
    {n : ℕ} {η : L} (hη : η ∈ combinedStageValue (n • (C + ∑ j, point2 (y j)))) (P : Place2 K L) :
    ∃ κ ≠ 0, IsRatioIntegral S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, hUOne, u0⟩ := P.uniformizer_spec
  have du := (deriv_uniformizer_ne_zero_and_val_eq d0 P hUOne).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.v_eq_sum_V du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, point2 (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ hKappaNe8 hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 hKappaNe8)) _), hk, ← exp_nsmul]
    exact mem_riemann_roch_iff_valuation_le.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end AtomwiseScaleBounds
open AtomwiseScaleBounds

theorem height_bound_of_valuation_restriction (h : WithSizeCriterion) : CurveHeightHypotheses.ExistsGrowthSystem := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨exists_fourth_roots, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → ContainsRationals V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : ContainsRationals (compositeValuationSubring W x) := rat _ fun a => (exists_fourth_roots a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.lowerEstimate K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := exists_derivation_divisor d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.mainBounds K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have hGammaNeZero : γ ≠ 0 := (lw _ hU sU).1.1
  have hEvalSetEq : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (compositeValuationSubring W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ compositeValuationSubring W x := by
    refine h.localCriterion K L W hW _ s _ exists_fourth_roots sU ⟨x₀, m₀, transcendental_iff_not_constant.2 ?_⟩ (fun O o hOAux => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := exists_place_of_valuation_subring O top o
      obtain ⟨κ, hKappaNe8, un, le⟩ := exists_scale_pole_bound ap.2 low d0 hC hη P
      have hValSetEqO : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact exists_power_series_correction O 16 hKappaNe8 ((hP _).2 le) ((div_mem_regularSubalgebra O hGammaNeZero κ).2
        ((h.finalBound3 K L Φ d S O γ κ (lw O (rat O fun a _ => o a) hOAux).1).1 (hValSetEqO ▸ un)))
    · exact exists_power_series_correction V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((div_mem_regularSubalgebra _ hGammaNeZero _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [ScaledPowerBound, hEvalSetEq, h.finalBound3 K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (div_mem_regularSubalgebra _ (pow_ne_zero _ hGammaNeZero) _).1 main

end ArithmeticCore.Pipeline.CurveHeightHypotheses
