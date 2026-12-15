/- Reading edition
Under separation and size hypotheses for two stage chains, bounds the change in a
transformed gathered sum’s squared norm after modifying two indexed profiles by 1/Zᵏ.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.B.BandUnionDisjointnessAndProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainNormVariation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem sq_norm_change_two_profiles_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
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
    |norm2 (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) ^ 2 - norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cBound, hcBound⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (κ + k + 1)
  refine ⟨cBound + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hmBound hmn hr hch hChainCondition hap hxy htx hty hle hQ
    hS1 hS2 hFourthPower2 hCoordCondition5 hqz hadm hX hj₁ hj₂ hF hF' hKernelEq
  have hTwoLeParam : 2 ≤ E.depth6 := (hE.mono (by omega)).1
  have hEBound := hcBound E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.ImportedChain m l (F' l) := fun l hl =>
    ⟨F', ⟨hChainCondition.1, fun i' hi' => hChainCondition.2.1 i' (by omega), fun i' hi' => hChainCondition.2.2 i' (by omega)⟩, rfl⟩
  have hXNondeg : ∀ z, Uniform2 (X z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hX).1 z
  have key : ∀ b : ι → GaloisWeightFamily L, (∀ z, GaloisWeightFamily.On2 E.g m (b z)) →
      |norm2 (E.S.reduce2 (E.combinedOutput b q X)) ^ 2 - ∑ z, ZetaTheory.totalCrossEnergy m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hb z⟩
    have hN : ∀ z, InFixedPolar (E.ℛ.evalOrZero (b z) (q z) (X z)) := fun z => E.ℛ.outputNode _ (hT z) (hadm z) (hXNondeg z)
    have hFixedByStabilizer : ∀ z, Invariant2 (X z) (E.ℛ.evalOrZero (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (hXNondeg z)
    have h1 : norm2 (E.S.reduce2 (E.combinedOutput b q X)) ^ 2 =
        ∑ z, pairing2 (E.ℛ.evalOrZero (b z) (q z) (X z)) (E.ℛ.evalOrZero (b z) (q z) (X z)) := by
      rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S, ← MetricCone.inner_self]
      exact ZetaTheory.RealizationSystem.gram_finset_box_sum hX (fun z => E.ℛ.evalOrZero (b z) (q z) (X z)) (fun z => E.ℛ.evalOrZero (b z) (q z) (X z))
        hN hN hFixedByStabilizer hFixedByStabilizer
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) hTwoLeParam (hT z) (hT z) (hadm z) (hXNondeg z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, GaloisWeightFamily.On2 E.g m (E.weightLevelSet (F' (t z).2)) := fun z =>
    ZetaTheory.BandProfile.boundedProfile_on_of_admissible E (hchain _ (hle z).2)
  have hswap : swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y =
      fun z => E.weightLevelSet (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [swapProfiles, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, ZetaTheory.totalCrossEnergy m (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y z)
      (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y z) =
      ∑ z, ZetaTheory.totalCrossEnergy m (E.weightLevelSet (F' (t z).2)) (E.weightLevelSet (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => ZetaTheory.totalCrossEnergy m (E.weightLevelSet (F' (t z).2)) (E.weightLevelSet (F' (t z).2)))
  rw [hsum] at hB
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hInvZPowNonneg : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left hEBound hcard0).trans (mul_le_mul_of_nonneg_right hcard hInvZPowNonneg)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have hTwiceInvZProductLe : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have hInvZPowPos : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end ZetaTheory.ZeroDensityData2.StageChainNormVariation

end
