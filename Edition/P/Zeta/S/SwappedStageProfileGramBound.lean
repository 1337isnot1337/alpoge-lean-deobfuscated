/- Reading edition
Bounds a Gram pairing involving a transvection by the pairing obtained by swapping two
profiles in the second family, plus Z⁻ᵏ.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.ChainEndpointProfileStability
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.H.HeightApproximationModulusSelection
public import P.Zeta.M.ModulusCastAndPairTransvection
public import P.Zeta.G.GatheredSumTwoIndexSplit
public import P.Zeta.T.ThreeTermConeGramPerturbation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainComparisons
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem gram_box_gather_le_gram_add_inv_pow (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o)))) ≤
      pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := ThreeTermGramBound.gathered_pairing_comparison (L := L) κ k
  obtain ⟨c₂, hConstantBound⟩ := level_stability_of_chain_endpoint (L := L) hH k'
  obtain ⟨c₄, hA⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 hMoment hmn hr hch hCharAux _ hxy htx hScaledY hle hQ
    hS hS2 hFourthPower2 hCoordCondition5 hqz hadm hIndexJ _ _ _ hStepCondition _
  have hWithinFirst : E.withinBounds c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have hWithinSecond : E.withinBounds c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hWithinFourth : E.withinBounds c₄ := hE.mono (le_max_right _ _)
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.primeBound
    show 1 < (E.p.1.P : ℕ)
    omega
  have hRSumLeE : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have hFCondition : ∀ l, l ≤ r₁ → E.ImportedChain m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have hImportedRight : ∀ l, l ≤ r₂ → E.ImportedChain m l (F' l) := fun l hl =>
    ⟨F', ⟨hCharAux.1, fun i' hi' => hCharAux.2.1 i' (by omega), fun i' hi' => hCharAux.2.2 i' (by omega)⟩, rfl⟩
  have hLevelLeft : ∀ l, l ≤ r₁ → E.liftStable m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.weightLevelSet (F l)) := fun l hl =>
    liftStable.mono le_rfl (by omega) le_rfl (hConstantBound E hWithinSecond m l (F l) hm1 hMoment hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hFCondition l hl))
  have hWeightLevelBound : ∀ l, l ≤ r₂ → E.liftStable m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.weightLevelSet (F' l)) := fun l hl =>
    liftStable.mono le_rfl (by omega) le_rfl (hConstantBound E hWithinSecond m l (F' l) hm1 hMoment hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hImportedRight l hl))
  have hSizeLeft2 : ∀ l, l ≤ r₁ → ∀ n, IsAdmissibleExtension E.w E.sc m n → E.SizeParams m (E.weightLevelSet (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, hMoment, BandProfile.boundedProfile_on_of_admissible E (hFCondition l hl), hn⟩
  have hWeightLevelExtension : ∀ l, l ≤ r₂ → ∀ n, IsAdmissibleExtension E.w E.sc m n → E.SizeParams m (E.weightLevelSet (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, hMoment, BandProfile.boundedProfile_on_of_admissible E (hImportedRight l hl), hn⟩
  have hAx : IsAdmissibleExtension E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← hCoordCondition5]
    exact hadm x
  have hAdmissiblePPow : IsAdmissibleExtension E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have hAdmissiblePPowAt : ∀ z : OtherIndices x y, IsAdmissibleExtension E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have hAdmissibleProduct : IsAdmissibleExtension E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E hWithinFourth m (r₁ + r₂) _ hm1 hMoment hmn hr hFourthPower2
  have hSizeLeftAt : ∀ z, E.SizeParams m (E.weightLevelSet (F (t z).1)) (q z) := fun z => hSizeLeft2 _ (hle z).1 _ (hadm z)
  have hSizeRightAt : ∀ z, E.SizeParams m (E.weightLevelSet (F' (t z).2)) (q z) := fun z => hWeightLevelExtension _ (hle z).2 _ (hadm z)
  have hSizeFPrime : ∀ z, E.SizeParams m (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [swapProfiles]
    split_ifs
    · exact hWeightLevelExtension _ (hle y).2 _ (hadm z)
    · exact hWeightLevelExtension _ (hle x).2 _ (hadm z)
    · exact hWeightLevelExtension _ (hle z).2 _ (hadm z)
  have hFirstLevelEstimate := GatheredSumTwoSplit.gathered_sum_split_two E hxy (fun z => E.weightLevelSet (F (t z).1)) m q X hCoordCondition5 hqz hIndexJ hSizeLeftAt
  have hSecondLevelEstimate := PairTransvection.gather_family_split_two_coordinates E hxy (fun z => E.weightLevelSet (F' (t z).2)) m q X
    (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o)) hCoordCondition5 hqz hIndexJ hSizeRightAt
    (by
      rw [Function.update_self]
      exact PairTransvection.transvection_one_eq_addMod E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have hRestrictedLevelEstimate := GatheredSumTwoSplit.gathered_sum_split_two E hxy (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) m q X hCoordCondition5 hqz hIndexJ
    hSizeFPrime
  have hsx : swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y x = E.weightLevelSet (F' (t y).2) := by simp [swapProfiles]
  have hsy : swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y y = E.weightLevelSet (F' (t x).2) := by simp [swapProfiles, hyx]
  have hRestrictedLevelsEq : (fun z : OtherIndices x y => swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y z.1) =
      fun z => E.weightLevelSet (F' (t z.1).2) := by
    funext z
    simp [swapProfiles, z.2.1, z.2.2]
  rw [hsx, hsy, hRestrictedLevelsEq] at hRestrictedLevelEstimate
  rw [hFirstLevelEstimate, hSecondLevelEstimate, hRestrictedLevelEstimate]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [hScaledY]
  have hs : ∀ τ₀ k₀ μ, E.weightLevelSet (F' (t y).2) τ₀ k₀ μ ≤ E.weightLevelSet (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => PairTransvection.weight_level_set_mono E (fun τ₁ j₃ => by
      rw [hStepCondition]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E hWithinFirst m (r₁ + r₂) e (E.weightLevelSet (F (t x).1)) (E.weightLevelSet (F (t y).1)) (E.weightLevelSet (F' (t x).2))
    (E.weightLevelSet (F' (t y).2)) (fun z => E.weightLevelSet (F (t z.1).1)) (fun z => E.weightLevelSet (F' (t z.1).2)) (PairTransvection.castMod2 hCoordCondition5 (X x))
    (PairTransvection.castMod2 (hqz y hxy.symm) (X y)) (fun z => PairTransvection.castMod2 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hRSumLeE hs
    (hSizeLeft2 _ (hle x).1 _ hAx) (hSizeLeft2 _ (hle y).1 _ hAdmissiblePPow) (hSizeLeft2 _ (hle y).1 _ hAdmissibleProduct)
    (hWeightLevelExtension _ (hle y).2 _ hAdmissiblePPow) (hWeightLevelExtension _ (hle y).2 _ hAx) (hWeightLevelExtension _ (hle x).2 _ hAdmissiblePPow)
    (hWeightLevelExtension _ (hle x).2 _ hAx) (hWeightLevelExtension _ (hle x).2 _ hAdmissibleProduct)
    (fun z => hSizeLeft2 _ (hle z.1).1 _ (hAdmissiblePPowAt z)) (fun z => hWeightLevelExtension _ (hle z.1).2 _ (hAdmissiblePPowAt z))
    (hLevelLeft _ (hle x).1) (hLevelLeft _ (hle y).1) (hWeightLevelBound _ (hle y).2) (hWeightLevelBound _ (hle x).2)
    (fun z => hLevelLeft _ (hle z.1).1) (fun z => hWeightLevelBound _ (hle z.1).2) hS hS2 hFourthPower2
    (PairTransvection.nondegenerate_split_family E hxy q X hCoordCondition5 hqz hIndexJ)
  exact hfin

end ZetaTheory.ZeroDensityData2.StageChainComparisons

end
