/- Reading edition
Proves an asymptotic upper bound on the Gram pairing between a transferred family after a
unit transvection update at one site and the uniformized element of that site along two
stage chains.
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
public import P.Zeta.D.DualChainFinalAssembly
public import P.Zeta.M.ModulusCastAndPairTransvection
public import P.Zeta.T.TransvectedGatherGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem transvection_gram_upper_bound (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o)))) (E.S.stepFiber (X x)) ≤ totalWeightSum m (E.weightLevelSet (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := PairTransvection.gram_transvected_gather_le (L := L) κ k
  obtain ⟨c₂, hKSpec⟩ := level_stability_of_chain_endpoint (L := L) hH k'
  obtain ⟨c₃, hN⟩ := exists_bound_weight_level_set_sizes (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 hMoment hmn hr hch hCharAux hPowAux hxy htx hScaledY hle hQ
    hS hS2 hFourthPower2 hCoordCondition5 hqz hadm hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  have hWithinFirst : E.withinBounds c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have hWithinSecond : E.withinBounds c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hWithinBoundsThree : E.withinBounds c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hWithinBoundsFour : E.withinBounds c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hNResult := (hN E hWithinBoundsThree m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 hMoment hmn hr hch hCharAux hPowAux hxy htx hScaledY hle hQ
    hS hS2 hFourthPower2 hCoordCondition5 hqz hadm hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq).2.2.2.2.1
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
  have hchain : ∀ l, l ≤ r₂ → E.ImportedChain m l (F' l) := fun l hl =>
    ⟨F', ⟨hCharAux.1, fun i' hi' => hCharAux.2.1 i' (by omega), fun i' hi' => hCharAux.2.2 i' (by omega)⟩, rfl⟩
  have hWeightLevelBound : ∀ l, l ≤ r₂ → E.liftStable m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.weightLevelSet (F' l)) := fun l hl =>
    liftStable.mono le_rfl (by omega) le_rfl (hKSpec E hWithinSecond m l (F' l) hm1 hMoment hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have hWeightLevelExtension : ∀ l, l ≤ r₂ → ∀ n, IsAdmissibleExtension E.w E.sc m n → E.SizeParams m (E.weightLevelSet (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, hMoment, BandProfile.boundedProfile_on_of_admissible E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : IsAdmissibleExtension E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← hCoordCondition5]
    exact hadm x
  have hAdmissiblePPow : IsAdmissibleExtension E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have hAdmissibleProduct : IsAdmissibleExtension E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E hWithinBoundsFour m (r₁ + r₂) _ hm1 hMoment hmn hr hFourthPower2
  have hAdmissibleQ : ∀ z, E.SizeParams m (E.weightLevelSet (F' (t z).2)) (q z) := fun z => hWeightLevelExtension _ (hle z).2 _ (hadm z)
  have key := PairTransvection.gather_family_split_two_coordinates E hxy (fun z => E.weightLevelSet (F' (t z).2)) m q X
    (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o)) hCoordCondition5 hqz hIndexJ hAdmissibleQ
    (by
      rw [Function.update_self]
      exact PairTransvection.transvection_one_eq_addMod E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, PairTransvection.uniformization_eq_castMod E hCoordCondition5 (X x)]
  rw [PairTransvection.uniformization_eq_castMod E hCoordCondition5 (X x)] at hNResult
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [hScaledY]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.weightLevelSet (F' j) τ₀ k₀ μ ≤ E.weightLevelSet (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    PairTransvection.weight_level_set_mono E (fun τ₁ j₃ => by
      rw [hIndex8]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E hWithinFirst m (r₁ + r₂) e (E.weightLevelSet (F' j)) (E.weightLevelSet (F' (j + 1))) (fun z => E.weightLevelSet (F' (t z.1).2))
    (PairTransvection.castMod2 hCoordCondition5 (X x)) (PairTransvection.castMod2 (hqz y hxy.symm) (X y))
    (fun z => PairTransvection.castMod2 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hRSumLeE hs
    (hWeightLevelExtension j (by omega) _ hAdmissiblePPow) (hWeightLevelExtension j (by omega) _ hAx) (hWeightLevelExtension (j + 1) hj1 _ hAx) (hWeightLevelExtension (j + 1) hj1 _ hAdmissibleProduct)
    (fun z => hWeightLevelExtension _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (hWeightLevelBound j (by omega)) (hWeightLevelBound (j + 1) hj1) (fun z => hWeightLevelBound _ (hle z.1).2) hS hFourthPower2
    (PairTransvection.nondegenerate_split_family E hxy q X hCoordCondition5 hqz hIndexJ) hNResult
  convert hfin using 5

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
