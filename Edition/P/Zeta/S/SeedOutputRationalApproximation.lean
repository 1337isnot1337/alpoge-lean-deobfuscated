/- Reading edition
Assuming band approximants exist, shows the seed output of nondegenerate inputs lies
within 2 x^(−12) √(x I) of a rational point with height Z and denominator bound D.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.R.ReversedProfileStepIdentities
public import P.Zeta.S.SetupScaleParameterBounds
public import P.Zeta.B.BoxSumDistanceAndInlProjection

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

theorem exists_rat_near_seedOutput (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
    ∃ y : Support2.w.W.M.F, Support2.w.IsRat y R.Z Support2.D ∧
      dist y (seedOutput R X) ≤ 2 * Support2.x ^ (-12 : ℝ) * Real.sqrt (Support2.x * Support2.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ReflectedProfiles.reflected_profile_assembly hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ReflectedProfiles.setup_scale_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ bound5 (le_trans (le_max_left _ _) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, k₂⟩ := h₂ bound5 (le_trans (le_max_right _ _) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ x₂, fun Support2 R hx X blockPoints hXAux => ?_⟩
  haveI := Support2.qNeZero
  have hU : Uniform2 fun o (ν : Fin Support2.N) => X (.inl ν) o :=
    ReflectedProfiles.nondegenerate_sum_inl_component (fun o => ((fun k => X k o), fun b => blockPoints b o)) hXAux
  obtain ⟨y, hy, hdy⟩ := Support2.hChoice4 (fun ν => X (.inl ν)) hU
  obtain ⟨hDenom, hnum⟩ := k₂ Support2 R (le_trans (le_max_right _ _) hx)
  have hInlBound := k₁ Support2 R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hDenom, hy.ht⟩, ?_⟩
  have hDistBound : dist (Support2.w.combinedConjugateBoxSum Support2.J fun ν => X (.inl ν)) (seedOutput R X) ≤
      Support2.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (Support2.w.combinedConjugateBoxSum Support2.J fun ν => X (.inl ν)) (seedOutput R X)
        ≤ ∑ ν : Fin Support2.N, dist (Support2.w.sumVanishingWeights (Support2.J ν) (X (.inl ν)))
            (R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inl ν))) Support2.q (X (.inl ν))) :=
          ReflectedProfiles.dist_finset_box_sum_le_sum_dist16 _ _ _
      _ ≤ ∑ slot5 : Fin Support2.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => hInlBound ν
      _ = Support2.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin Support2.N)) = Real.sqrt Support2.N := by simp
  calc dist y (seedOutput R X)
      ≤ dist y (Support2.w.combinedConjugateBoxSum Support2.J fun ν => X (.inl ν)) + dist (Support2.w.combinedConjugateBoxSum Support2.J fun ν => X (.inl ν)) (seedOutput R X) :=
        dist_triangle _ _ _
    _ ≤ Support2.x ^ (-A) * Real.sqrt Support2.N + Support2.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) hDistBound
    _ ≤ 2 * Support2.x ^ (-12 : ℝ) * Real.sqrt (Support2.x * Support2.I) := hnum

end OutputSplit

end ZetaTheory
