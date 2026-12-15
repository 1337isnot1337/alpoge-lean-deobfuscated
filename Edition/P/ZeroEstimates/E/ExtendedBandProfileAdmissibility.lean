/- Reading edition
Proves that interval indicator profiles are constant on grid bands and establishes
admissibility of an extended profile family for admissible moduli.
-/

module
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility
public import P.ZeroEstimates.U.UniformToGradedFamilyConstruction
public import P.ZeroEstimates.S.StagedRectangleDepletion
public import P.ZeroEstimates.G.GridLayerStepIntegrals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.SizeBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem is_band_constant_band_indicator_profile (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsBandConstant (g.bandIndicatorProfile i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.schemeTensor i →
      ∀ i', (g.schemeTensor i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (ZeroEstimates.ShiftedStep.grid_intervals_disjoint g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem extended_band_family_of_prime_powers (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (AlgNumbers : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.IsAdmissibleModulus2 (AlgNumbers γ)) :
    K.IsAdmissibleProfileFamily AlgNumbers (Setup2.extendProfile (Sum.inl : κ → κ ⊕ Unit) σ fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)) := by
  classical
  have hP : (1 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hOneLePPow : (1 : ℝ) ≤ residuePrimePower p := one_le_pow₀ hP
  have hZeroProfile : IsDecreasingProfile sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsBandConstant (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [Setup2.extendProfile]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := interior_band_profile_bounds g (K.iA α) hOneLePPow
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.one_le_n hm')⟩,
        is_band_constant_band_indicator_profile g (K.hIndexLeK α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact hZeroProfile
  · exact hZeroProfile

end ZeroEstimates.Field.Quantitative2.LowerBound.SizeBounds2
