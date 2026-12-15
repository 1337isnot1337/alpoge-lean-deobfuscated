/- Reading edition
States the assembled sphere cap estimate that, for sufficiently large constants, combines
regularity, partition and Galois digit hypotheses into a uniform bound across all
admissible families.
-/

module
public import P.AuxiliaryBounds.C.CapIterationAuxiliaryLemmas
import P.AuxiliaryBounds.S.SphereCapCardinalityBounds
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.SphereCapAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
  {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}

open Classical in
theorem graded_piece_map_le : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      sc.T * √(2 * ((sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
          2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints))) +
          U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) ≤
        sc.T ^ (-10 : ℤ) := by
  intro c₂ cF hc₂
  obtain ⟨c₀, hc₀⟩ := refined_context_derived_bound (L := L) c₂ cF hc₂
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s H U p hp => ?_⟩
  letI := U.lv.modulusNeZero
  have hN2 := hc₀ c hc w sc g σ κ iA tA S q J Θ X V Ps s H U
  have hInnerScaleTEq : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  set T := sc.T with hTDef
  set N := norm2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) with hNEq3
  set k : ℝ := (Fintype.card κ : ℝ) with hKEqCard
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hTPos : 0 < T := by linarith
  have hk : k ≤ T := H.card
  have hKNonneg : 0 ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.n_le_T2
  have hNCastNonneg : (0 : ℝ) ≤ sc.n := by positivity
  have hNe : N = norm2 (U.lv.Λ.point2 U.lv.copyPoints) := (ZeroEstimates.Field.LocalExpansionData.degree_reduce (h := w.toLocalExpansionData) p _).2
  have hNNonneg : 0 ≤ N := by rw [hNe]; exact dist_nonneg
  have hN : N ≤ T ^ 3 := by
    rw [hNe]
    have h0 : 0 ≤ norm2 (U.lv.Λ.point2 U.lv.copyPoints) := dist_nonneg
    by_contra hlt
    push_neg at hlt
    have : (T ^ 3) ^ 2 < norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 := by
      have h3 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have h6 : (T ^ 3) ^ 2 = T ^ 6 := by ring
    linarith
  set a : ℝ := T⁻¹ with hAEq7
  have ha0 : 0 < a := inv_pos.mpr hTPos
  have hTMulAEqOne : T * a = 1 := mul_inv_cancel₀ hTPos.ne'
  have hALeHundredth : a ≤ 1 / 100 := by
    rw [hAEq7, one_div]; exact inv_anti₀ (by norm_num) hHundredLeT
  have hALeOne : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, hAEq7, inv_pow]
  have hInnerTNegNine : U.sc₂.T ^ (-9 : ℤ) = a ^ 270 := by rw [hInnerScaleTEq]; exact hz 9
  have hInnerTNegTen : U.sc₂.T ^ (-10 : ℤ) = a ^ 300 := by rw [hInnerScaleTEq]; exact hz 10
  have hInnerTNegFour : U.sc₂.T ^ (-4 : ℤ) = a ^ 120 := by rw [hInnerScaleTEq]; exact hz 4
  have hInvTPowThirty : (T ^ 30)⁻¹ = a ^ 30 := by rw [hAEq7, inv_pow]
  have hTNegTen : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, hAEq7, inv_pow]
  rw [hInnerTNegNine, hInnerTNegTen, hInnerTNegFour, hInvTPowThirty, hTNegTen]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le hALeOne hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [hTMulAEqOne]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [hTMulAEqOne, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [hTMulAEqOne]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [hTMulAEqOne]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have h6 : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.SphereCapAssembly
