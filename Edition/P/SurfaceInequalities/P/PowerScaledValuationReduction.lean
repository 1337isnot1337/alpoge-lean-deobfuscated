/- Reading edition
Shows that μ(θ)ρ ≤ 1 and μ(φ/θʷ) ≤ 1 give μ(φ)ρʷ ≤ 1, and uses this to prove a level
parameter reduction statement.
-/

import P.SurfaceInequalities.F.FrameReductionStatements
import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace GrowthBasisReduction

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (hThetaNe9 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w hThetaNe9)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end GrowthBasisReduction

theorem level_parameter_reduction : GrowthBasisReduction := by
  intro hPL hFAux hLogLeS hSplitData hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg hMulLe hLevelParam hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.exists_primes_under_ker_containing_and_avoiding F
  have hXLe : indexWeight X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (hMulLe w hw)).2 j, fun v β hA hv => ?_⟩
  have hvEq : ∀ x, v x = (β x : ℝ) := fun x => congrFun hv x
  have hFactorialVal : v (N.factorial : Qbar) = 1 := hA.natCast_eq_one_of_place_eq_one hLevelParam
  have hBetaFactorial : β (N.factorial : Qbar) = 1 := by
    have := hFactorialVal; rw [hvEq] at this; exact_mod_cast this
  have hvp : v (P.p l : Qbar) < 1 := hA.natCast_lt_one_of_place_lt_one (P.lt l)
  have hBetaPLt : β (P.p l : Qbar) < 1 := by
    have := hvp; rw [hvEq] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.apply_le_one a)
  have hCoverBound : ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.IsDefinedOver F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap Qbar K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := hLogLeS K X s b hP.branch v β N hv hXLe c ρ hρ μ hD
    obtain ⟨θ, hThetaNe9, hMuBound, hThetaLeG, hConseq⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, hThetaNe9, ?_, fun w hw j => hThetaLeG w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 hMuBound
      rwa [hFactorialVal, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := hConseq hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [hFactorialVal, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have hwMulLe := hMulLe w hw
    rw [← hv]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) hv hXLe hFactorialVal hp0 hvp (by omega)
      (((hFAux K X).1 g w hgen hg hwMulLe).2 _ (h1 w hwMulLe).1) (h1 w hwMulLe).1 (fun j c ρ hρ μ hD => ?_) (hCA w hwMulLe)
    obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, -⟩ := hCoverBound c ρ hρ μ hD
    exact GrowthBasisReduction.low hThetaNe9 hρ hThetaVal2 (hThetaLeG w hwMulLe j)
  · obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, -⟩ := hCoverBound c ρ hρ μ hD
    exact GrowthBasisReduction.low hThetaNe9 hρ hThetaVal2 (hThetaLeG w (hMulLe w hw) j)
  · have hR := hSplitData F K n C X s N b β (P.p l) T i hP hp0 hBetaPLt
    refine ⟨hR.toFinset, fun ρ hρ hRMem μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.IsDefinedOver F φ} ∉ T := fun h => hRMem (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, hConseq⟩ := hCoverBound (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := hConseq hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have hwMulLe := hMulLe w hw
    obtain ⟨a, ha⟩ := h3 w hwMulLe j
    obtain ⟨a', ha'⟩ := h3 w hwMulLe j'
    exact hW K X s b hP.branch β N w hXLe hBetaFactorial (b i) ρ hρ μ hD θ (G w j) (G w j') a a' hThetaNe9 hThetaVal2
      (hThetaLeG w hwMulLe j) (hThetaLeG w hwMulLe j') ha ha'

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
