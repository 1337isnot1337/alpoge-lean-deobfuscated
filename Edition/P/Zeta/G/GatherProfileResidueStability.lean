/- Reading edition
Under band approximation, establishes stability to tolerance 1/Zᵏ for every frame profile
eⱼ when the input residues disagree on at most τ/8.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem gather_profile_residue_stable (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (F : E.DescentStepData) (j : ℕ),
    E.liftStable F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := ZeroDensityData2.weight_stability_of_level_bound hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : ZeroDensityData2.WeightProfile L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : ZeroDensityData2.DepthProfile L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hβ : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [ZeroDensityData2.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos hOneLeZ)).le
  have hAPos : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos hOneLeZ)
  have hImageEqBasis : E.weight3 v = F.e j := by
    funext τ' k' μ
    simp only [ZeroDensityData2.weight3, ZeroDensityData2.DescentStepData.e, ZeroDensityData2.levelWeight5, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.hIndexLt4)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.hOneLeM6 F.mLeN
  rw [← hImageEqBasis]
  refine hc E hE F.m' F.r v f hm' F.hMPrimeLeZ F.hMPrimeLeN ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    linarith [F.hMPrimeLeZ]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [hImageEqBasis]
    exact Auxiliary28.AdjacentStep.profile_on_grid F j
  · rw [hImageEqBasis]
    intro τ' k' μ
    simp only [ZeroDensityData2.DescentStepData.e, ZeroDensityData2.levelWeight5, ZeroDensityData2.weightLevelSet]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.bandSet j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.hIndexLt4))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one hAPos, hA]
        exact le_trans (F.hAlphaLeSigma2 _) (F.sigma_le _)
      · rw [F.hAlphaZeroFrom (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold ZeroDensityData2.classMass
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2

end
