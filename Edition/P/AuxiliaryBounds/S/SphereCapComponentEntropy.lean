/- Reading edition
Within a sphere cap framework, provides a constant threshold for bounding component
entropy by signed differences across prime stage contexts with normalized rectangle
families.
-/

module
public import P.AuxiliaryBounds.C.CapIterationAuxiliaryLemmas
public import P.AuxiliaryBounds.S.SphereCapCardinalityBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ComponentEntropy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
  {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}

open Classical in
theorem exists_uniform_threshold_for_sphere_caps : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ m : ℝ, 0 ≤ m → m ≤ g.β * sc.T →
      m * sc.T ^ (-10 : ℤ) + 2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 ≤ g.β / (4 * sc.T) := by
  intro c₂ cF hc₂
  obtain ⟨c₆, h₆⟩ := refined_context_derived_bound (L := L) c₂ cF hc₂
  refine ⟨max 10 c₆, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.modulusNeZero
  intro m hm0 hm
  have hTenLeC : 10 ≤ c := (le_max_left _ _).trans hc
  have hSixthConstLeC : c₆ ≤ c := (le_max_right _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowCLeBeta : sc.T ^ c ≤ g.β := hyp.hGood14.1.2.2.2.1
  have hT10LeBeta : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT hTenLeC) hTPowCLeBeta
  have hPointNormBound : norm2 (U.lv.Λ.point2 U.lv.copyPoints) ≤ sc.T ^ 3 := by
    have h2 := h₆ c hSixthConstLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp U
    have h0 : 0 ≤ norm2 (U.lv.Λ.point2 U.lv.copyPoints) := normOf_nonneg _
    by_contra hcon
    push_neg at hcon
    have h3 : 0 ≤ sc.T ^ 3 := by positivity
    have : (sc.T ^ 3) ^ 2 < norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 := by nlinarith
    have h6 : (sc.T ^ 3) ^ 2 = sc.T ^ 6 := by ring
    linarith
  have hPointComponentNormBound : norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 ≤ sc.T ^ 3 := le_trans (Filtration2.norm_truncation_le (FiniteRankModel.lattice_unitDim_eq.trans w.W.mass) _) hPointNormBound
  have hSixteenT4LeT10 : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by
    have h6 : (16 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 6 * sc.T ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have hEightT2LeT10 : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by
    have hEightLeT8 : (8 : ℝ) ≤ sc.T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 8 * sc.T ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hEightLeT8 (by positivity)
  have hBetaNonneg : 0 ≤ g.β := le_trans (by positivity) hT10LeBeta
  have hA : m * sc.T ^ (-10 : ℤ) ≤ g.β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : m * (sc.T ^ 10)⁻¹ ≤ g.β * sc.T * (sc.T ^ 10)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g.β * sc.T * (8 * sc.T) = g.β * (8 * sc.T ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hEightT2LeT10 hBetaNonneg
  have hB : 2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 ≤ g.β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 * (8 * sc.T) ≤ 2 * sc.T ^ 3 * (8 * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * sc.T ^ 3 * (8 * sc.T) = 16 * sc.T ^ 4 := by ring
    linarith
  have hsum : g.β / (8 * sc.T) + g.β / (8 * sc.T) = g.β / (4 * sc.T) := by
    field_simp; ring
  linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.ComponentEntropy
