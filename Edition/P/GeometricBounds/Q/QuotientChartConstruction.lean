/- Reading edition
Shows that a product of regular functions, each nonzero somewhere on a connected finite
cover, is nonzero somewhere, then builds a scaled chart with coordinates fᵢ/h avoiding
zeros of g and h.
-/

import P.GeometricBounds.R.RegularNumeratorsForRatioJacobians
import P.GeometricBounds.S.SimpleRootRelationsAndJacobianRank
import P.GeometricBounds.N.NonsingularHolomorphicCoordinateChanges
import P.GeometricBounds.F.FiniteCoverCriteria

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.LeadingScaledAuto
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem exists_mul_ne_zero_of_regular (sh : BranchedDomainBasicProperties) (hU : U.IsConnectedFiniteCover) (hg : U.IsRegularFunction g) (hh : U.IsRegularFunction h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (exists_simultaneous_ne_zero sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem exists_quotient_chart_avoiding_zeros (hl : Hyperbolic2.holomorphicMeanValueAndMontel) (sh : BranchedDomainBasicProperties) (hHeight33 : RegularFunctionFacts) (al : RatioDependenceAndSeparability)
    (pa : RegularCoordinateDerivatives) (hU : U.IsConnectedFiniteCover) (hg : U.IsRegularFunction g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.IsRegularFunction (f i))
    (hh : U.IsRegularFunction h) (hi : U.Indep f h) :
    ∃ V J, U.IsLeadingScaledAuto V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, hDetAux4⟩ := exists_regular_ratio_jacobian_numerator pa hU.1 hf hh
  obtain ⟨valSub, σ₀, hSigmaZero, pZero, hGen2, hh₀, hd₀⟩ := exists_ratio_jacobian_ne_zero_of_indep sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ pZero, (hSigmaZero.2.2 _ hGen2).1, fun e => hd₀ (by rw [hDetAux4 valSub σ₀ hSigmaZero pZero hGen2 hh₀, e, zero_mul])⟩
  have hH : U.IsRegularFunction fun x => h x * (g x * K x) := regular_mul2 hh (regular_mul2 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := exists_mul_ne_zero_of_regular sh hU hh (regular_mul2 hg hK)
    ⟨σ₀ pZero, (hSigmaZero.2.2 _ hGen2).1, hh₀⟩ (exists_mul_ne_zero_of_regular sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := exists_weighted_growth_bound al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, hGDivE⟩ := fraction_bounds_eval_ratios hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [hGDivE x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : BranchedDomain X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have hOmegaPos : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [hGDivE x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have hHReal : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (hHReal x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (hHReal x hx))
  have hIndexJ : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : IsHolomorphicChartChange U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => nonvanishing_set_mem_nhdsWithin sh hU.1 (regular_mul2 hH hG).1 hx.1 hx.2
      holomorphic2 := fun i => holomorphic_congr (holomorphic_mul (holomorphic_cutOut hs (hf i).1) (holomorphic_inv (holomorphic_cutOut hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (hDetAux4 O σ hσ ξ hξ (hh' _ hx)).trans_ne (hIndexJ _ hx) }
  have hC : ∀ x ∈ V.Ω, WeightedCoordinateAndInverseBounds U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (hHReal x hx)
  have hcont : ∀ u, U.IsRegularFunction u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.IsFiniteCover := isFiniteCover_of_growth_budget sh hU.1 hH.1 hD hOmegaPos
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.isLocalHomeomorph_target hl sh hU.1) hC
  have hCongr3 : ∀ u, U.IsRegularFunction u → V.IsRegularFunction u := fun u hu => regular_restrict_of_inverse_regular hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => regular_of_growth_bound (a := 1) (hE.holomorphic_proj_coordinate sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (regular_of_growth_bound (a := 1) (hE.holomorphic_of_chart_change sh hU.1 (regular_inv_discriminant hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.holomorphic_of_chart_change sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, exists_mul_ne_zero_of_regular sh hU hH hG H₀ G₀,
    ⟨_, regular_mul2 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      regular_mul2 (hf i) (regular_mul2 (regular_mul2 hg hK) hG), fun x hx => ?_⟩⟩, hCongr3,
    regular_mul2 (hCongr3 K hK) (regular_pow ((hHeight33 n X V hV).2.2.2.2.1 h (hCongr3 h hh) hh') _), hIndexJ,
    fun O σ hσ ξ hξ hx => hDetAux4 O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (hHReal x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end ArithmeticCore.MilnorWood2.ChartCover2.LeadingScaledAuto
