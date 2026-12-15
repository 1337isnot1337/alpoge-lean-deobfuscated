/- Reading edition
Shows distinct grid cells are disjoint, band constancy survives grid extension, and copied
profiles are decreasing, band-constant on the extended grid and bounded by one.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem cells_disjoint_of_lt {g : ExtendedGridPoint} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.windowBand i)
    (hj : μ ∈ g.windowBand j) : False := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.eta_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos.le
  linarith [hi.2, hj.1]

private theorem band_constant_extended_grid {g : ExtendedGridPoint} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.IsBandConstant a) :
    (extendedGrid g T).IsBandConstant a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.windowBand i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj hJCondition => ?_
    exact cells_disjoint_of_lt (lt_of_lt_of_le hj hi) hJCondition hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem copy_profile_properties (g : ExtendedGridPoint) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (Place2 L))
    (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (hFLeN2 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : CopyIndex2 κ Ps n × (L ≃ₐ[ℚ] L)) :
    IsDecreasingProfile n (copyProfile g σ n iA tA S i) ∧ (extendedGrid g T).IsBandConstant (copyProfile g σ n iA tA S i) ∧
      ∀ m μ, copyProfile g σ n iA tA S i m μ ≤ 1 := by
  have hgen : ∀ IsShiftCompatible : RectangleRepresentation g, (∀ k, IsShiftCompatible.f k ≤ n) →
      IsDecreasingProfile n IsShiftCompatible.toBoundedStep ∧ (extendedGrid g T).IsBandConstant IsShiftCompatible.toBoundedStep ∧ ∀ m μ, IsShiftCompatible.toBoundedStep m μ ≤ 1 :=
    fun IsShiftCompatible h => ⟨IsShiftCompatible.toBoundedStep_isBounded h, band_constant_extended_grid T IsShiftCompatible.toBoundedStep_adapted, IsShiftCompatible.toBoundedStep_le_one⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [copyProfile]
    refine hgen _ fun k => ?_
    simp only [twoConjugateRectangles, ExtendedGridPoint.intervalRect]
    have h1 := hFLeN2 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [copyProfile, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [copyProfile, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := translated_copies_height_bounds g hσ n (iA x.2.1) (tA x.2.1) (lowerGridIndex g (iA x.2.1) (underlyingPrime x.1.1))
        (S x.2.1) (hFLeN2 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly
