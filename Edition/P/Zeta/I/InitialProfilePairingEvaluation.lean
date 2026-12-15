/- Reading edition
Evaluates the profile pairing between the descent weight profile and the initial step
profile as the ratio of the target value to the scaling factor using grid interval
disjointness.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem profile_pairing_e_zero_eq {E : ZeroDensityData2 L} (F : E.DescentStepData) :
    totalCrossEnergy F.m' (E.weight3 F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have hDisjoint11 : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.schemeTensor s) (E.g.schemeTensor t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.schemeTensor s) (E.g.schemeTensor t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.betaPos.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.etaPos.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have hDisjointCell : ∀ a b : ℕ, a ≠ b → Disjoint (E.bandSet a) (E.bandSet b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.bandSet a) (E.bandSet b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hTSpec⟩ := hy
      simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (hDisjoint11 s t h2.ne) hxs hTSpec
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.bandSet F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [ZeroDensityData2.bandSet, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.betaPos (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.bandSet F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have hIntegralEq4 : ∀ t : ℕ, ∫ μ in E.g.schemeTensor t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.betaPos (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.betaPos (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.betaPos.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.etaPos]
    rw [ExtendedGridPoint.schemeTensor, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.betaPos.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have hIntegralCell : ∫ μ in E.bandSet F.i, μ⁻¹ = E.bandWidth := by
    rw [ZeroDensityData2.bandSet, integral_biUnion_finset (s := fun t => E.g.schemeTensor t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [hIntegralEq4, Finset.sum_const, ZeroDensityData2.gradedFamily, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.hFiberCondition; omega), Nat.cast_one, ZeroDensityData2.bandWidth]
    · intro s _ t _ hst
      exact hDisjoint11 s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.betaPos (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have hAlphaSuccLe : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.hAlphaStep j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.betaPos.le (by linarith [E.sc.hundred_le_T])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.hAlphaZeroFrom k hk]
    · have h := antitone_nat_of_succ_le hAlphaSuccLe (le_of_lt (not_le.mp hk))
      rw [F.hAlphaZeroFrom F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.bandSet F.i → E.weight3 F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [ZeroDensityData2.weight3]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.bandSet j := fun h => Set.disjoint_left.mp (hDisjointCell F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.hIndexLt4) h
  have hIntegralByIndex : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.weight3 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.bandWidth * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have hIntegrandEq : ∀ μ, ((E.weight3 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.bandSet F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.bandSet F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [ZeroDensityData2.DescentStepData.e, ZeroDensityData2.levelWeight5, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [ZeroDensityData2.DescentStepData.e, ZeroDensityData2.levelWeight5, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ hIntegrandEq), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, hIntegralCell]
    ring
  have hWeightedAlphaSumEq : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.hAlphaZeroFrom k (by simpa using hk), zero_mul]
  unfold totalCrossEnergy crossEnergy
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => hIntegralByIndex k, ← Finset.sum_div, ← Finset.mul_sum,
      ZeroDensityData2.DescentStepData.γ, hWeightedAlphaSumEq]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [ZeroDensityData2.DescentStepData.e, ZeroDensityData2.levelWeight5, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound

end
