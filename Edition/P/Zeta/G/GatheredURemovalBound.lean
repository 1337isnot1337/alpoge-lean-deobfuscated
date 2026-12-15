/- Reading edition
Under band approximation and weight stability, removing the scaled gathered U sum from the
weighted X′ partition sum decreases the B evaluation by at most β/Zᵏ.
-/

module

public import P.Zeta.I.IndependentRemovalErrorAccumulation
public import P.Zeta.G.GatheredUAndPartitionFlatSubcone
public import P.Zeta.B.BaseAndAugmentedTailSmallness
public import P.Zeta.G.GatheredUTermDisjointSupport
public import P.Zeta.G.GatheredUDiagonalMembership
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem b_lower_bound_remove_gathered_u (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (DiscretizationSteps.hU8 F ⊞₂ F.profileTower)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (F.profileTower)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := BoundaryTerms.flat hH
  obtain ⟨c₂, h₂⟩ := BoundaryTerms.small hH
  obtain ⟨c₃, h₃⟩ := BoundaryTerms.pairwise_first_rows_independent hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.withinBounds (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.withinBounds c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.withinBounds c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, hMem, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have hANeZero : E.A ≠ 0 := by
    have hβ := E.g.betaPos
    have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ hZPos)).ne'
  have hR' : ∀ i, BoundaryTerms.gatheredUTerm F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [BoundaryTerms.gatheredUTerm, dif_neg hi]
      exact hMem.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, coneSum (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using hMem.zero
    | succ n ih =>
      rw [DigitPartitionGeometry.box_sum_range_succ hMem (fun i _ => hu i)]
      exact hMem.box _ ih _ (hu n)
  have hFamilyMemK : ∀ j, BoundaryTerms.hTLeL F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.profileTower ∈ 𝒦 := hMem.smul _ _ hτ
  have hBoxAssocOnK : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := DigitPartitionGeometry.box_translation_interchange hMem hx hy hMem.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, BoundaryTerms.hTLeL F j = BoundaryTerms.gatheredUTerm F j ⊞₂ BoundaryTerms.hTLeL F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold BoundaryTerms.hTLeL
    rw [hn, hn', DigitPartitionGeometry.finset_box_sum_range_succ_head hMem (fun i _ => hR' _), zero_add]
    congr 1
    apply DigitPartitionGeometry.finsetBoxSum_congr
    intro i _
    congr 1
    omega
  have hRLeZ : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.hMPrimeLeZ
  have key : E.S.b F.B (E.S.nu2 (E.A • (BoundaryTerms.hTLeL F 0 ⊞₂ (E.A)⁻¹ • F.profileTower))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.nu2 (E.A • (BoundaryTerms.hTLeL F F.S.r ⊞₂ (E.A)⁻¹ • F.profileTower))) :=
    BoundaryTerms.b_lower_bound_iterated_removal E.indep F.B hB F.S.r (BoundaryTerms.gatheredUTerm F) (BoundaryTerms.gatheredUTerm F) (BoundaryTerms.wt F)
      (fun j => E.S.nu2 (E.A • (BoundaryTerms.hTLeL F j ⊞₂ (E.A)⁻¹ • F.profileTower)))
      (fun j hj => BoundaryTerms.gathered_u_term_self_mem E F j hj) hw hap
      (fun j hj => by
        show E.S.nu2 (E.A • (BoundaryTerms.hTLeL F j ⊞₂ (E.A)⁻¹ • F.profileTower)) =
          E.S.nu2 (E.A • (BoundaryTerms.gatheredUTerm F j ⊞₂ (BoundaryTerms.hTLeL F (j + 1) ⊞₂ (E.A)⁻¹ • F.profileTower)))
        rw [hsplit j hj, hBoxAssocOnK _ _ _ (hR' j) (hFamilyMemK _) ht])
      (fun j _ => rfl)
  have err := BoundaryTerms.accumulated_error_le_beta_div_pow k E hk F.S.r hRLeZ
  have hlast : E.A • (BoundaryTerms.hTLeL F F.S.r ⊞₂ (E.A)⁻¹ • F.profileTower) = F.profileTower := by
    simp [BoundaryTerms.hTLeL, smul_smul, mul_inv_cancel₀ hANeZero]
  have hSmulBoxEq : E.A • (BoundaryTerms.hTLeL F 0 ⊞₂ (E.A)⁻¹ • F.profileTower) = DiscretizationSteps.hU8 F ⊞₂ F.profileTower := by
    rw [smul_box, smul_smul, mul_inv_cancel₀ hANeZero, one_smul]
    congr 1
    unfold DiscretizationSteps.hU8 ZeroDensityData2.combinedOutput BoundaryTerms.hTLeL
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [DigitPartitionGeometry.box_sum_range_eq_fin hMem (fun i _ => hR' i)]
    apply DigitPartitionGeometry.finsetBoxSum_congr
    intro i _
    rw [BoundaryTerms.gatheredUTerm, dif_pos i.isLt]
  rw [hlast, hSmulBoxEq] at key
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
