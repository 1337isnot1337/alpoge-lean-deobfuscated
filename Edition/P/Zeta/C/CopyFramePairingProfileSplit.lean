/- Reading edition
Shows that splitting the combined profile into its two summands inside the scaled
embedding argument does not decrease the pairing with the gathered copy sum beyond an
inverse-power error.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameProfileBounds
public import P.Zeta.R.ReducedModulusAdmissibility
public import P.Zeta.C.CopyFrameNormTriangleBounds
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.ZeroEstimates.R.RenamedLevelPlaceEstimates
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_le_split_profile_embedding (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : SampleDomain → ResidueVector E.w.D F.q,
      Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω)) →
      E.S.b (gatherWithCopies F X₀) (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (gatherWithCopies F X₀) (E.embedScaled (combinedCopyGather F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := CopyFramePrelims.exists_bound_admissible_extension (L := L)
  obtain ⟨c₂, hc₂⟩ := CopyFramePrelims.norm_gather_with_copies_le (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.depth6 := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.hOneLeM6
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ZetaTheory.IsAdmissibleExtension E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hNormLe2 : norm2 (gatherWithCopies F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have hXZeroNondeg : Uniform2 X₀ := Locality.nondegenerate_fst_of_pair (E := X₀) (E' := fun ω k => F.coords3 k ω) hU
  have hXs : Uniform2 (fun ω k => F.coords3 k ω) := Locality.nondegenerate_snd_of_pair (E := X₀) (E' := fun ω k => F.coords3 k ω) hU
  have hIndep := (nondegenerate_pair_iff (E := X₀) (E' := fun ω k => F.coords3 k ω)).mp hU |>.2.2
  have hCoordsNondegenerate : ∀ k', Uniform2 (F.coords3 k') := (nondegenerate_family_iff (E := F.coords3)).mp hXs |>.1
  have hProfileResult : ∀ a : GaloisWeightFamily L, GaloisWeightFamily.On2 E.g F.m a → ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, h⟩
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hAPos : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have hSplit : F.fixedSiteWeight = F.exceptionRateNNReal + F.c := CopyFramePrelims.fixed_weight_eq_exception_rate_add_c F
  have hBoundedProfile : GaloisWeightFamily.On2 E.g F.m F.fixedSiteWeight := by
    refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [ZeroDensityData2.fixedSiteProfile]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one hAPos).mpr (F.sigma_le k'))
      · exact zero_le
    · simp only [ZeroDensityData2.fixedSiteProfile]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k')) hAPos.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [ZeroDensityData2.fixedSiteProfile]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have hFirstProp := hProfileResult _ (CopyFramePrelims.bounded_profile_on_exception_rate F)
  have hSecondProp := hProfileResult _ (CopyFramePrelims.bounded_profile_on_c F)
  have hTs := hProfileResult _ (CopyFramePrelims.bounded_profile_on_s F)
  have hTop : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (F.exceptionRateNNReal + F.c) := hSplit ▸ hProfileResult _ hBoundedProfile
  have hd : dist (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀) (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀ ⊞₂ E.ℛ.evalOrZero F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [hSplit]
    exact ZetaTheory.RealizationSystem.dist_gather_add_box_le E.ℛ (by omega) hFirstProp hSecondProp hTop F.adm hXZeroNondeg
  have : E.w.W.IsDense := E.w.toExt.isDense
  have hsN : InFixedPolar (shiftCopiesGather F) :=
    ZetaTheory.RealizationSystem.in_fixed_polar_finset_box_sum2 hXs _ (fun k' => E.ℛ.outputNode _ hTs hq₁ (hCoordsNondegenerate k')) (fun k' => E.ℛ.fix _ hTs hq₁ (hCoordsNondegenerate k'))
  have hsF : Invariant2 (fun ω k' => F.coords3 k' ω) (shiftCopiesGather F) :=
    ZetaTheory.RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hXs _ (fun k' => E.ℛ.outputNode _ hTs hq₁ (hCoordsNondegenerate k')) (fun k' => E.ℛ.fix _ hTs hq₁ (hCoordsNondegenerate k'))
  have haF : Invariant2 X₀ (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀) := E.ℛ.fix X₀ hFirstProp F.adm hXZeroNondeg
  have hcF : Invariant2 X₀ (E.ℛ.evalOrZero F.c F.q X₀) := E.ℛ.fix X₀ hSecondProp F.adm hXZeroNondeg
  have hBoundEq := (dist_box_and_assoc_of_indep hIndep.symm hsN hsF haF hcF).2
  have hDecomp : combinedCopyGather F X₀ = shiftCopiesGather F ⊞₂ (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀ ⊞₂ E.ℛ.evalOrZero F.c F.q X₀) := by
    unfold combinedCopyGather
    rw [MetricCone.box_comm (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀) (shiftCopiesGather F), hBoundEq]
  have hP : dist (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F) (combinedCopyGather F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [hDecomp, MetricCone.box_comm (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀) (shiftCopiesGather F)]
    calc _ ≤ dist (shiftCopiesGather F) (shiftCopiesGather F) + dist (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀) (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀ ⊞₂ E.ℛ.evalOrZero F.c F.q X₀) :=
          MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have hMassOne : AuxiliaryTheory.mass2 (E.w.toLocalExpansionData.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact E.w.toLocalExpansionData.W.mass
  set u₁ := E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F with hu₁
  set vecTwo := combinedCopyGather F X₀ with hu₂
  have hv₁ : E.S.stageFactor.volume3 (E.S.stageFactor.nu2 (E.A • u₁)) = 0 := (E.S.stageFactor.center_properties _ 0).2.1
  have hv₂ : E.S.stageFactor.volume3 (E.S.stageFactor.nu2 (E.A • vecTwo)) = 0 := (E.S.stageFactor.center_properties _ 0).2.1
  have hn : dist (E.S.stageFactor.nu2 (E.A • u₁)) (E.S.stageFactor.nu2 (E.A • vecTwo)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.stageFactor.nu2 (E.A • u₁)) (E.S.stageFactor.nu2 (E.A • vecTwo)) ≤ dist (E.A • u₁).center2 (E.A • vecTwo).center2 :=
          (E.S.stageFactor.center_properties _ _).1
      _ ≤ dist (E.A • u₁) (E.A • vecTwo) := AuxiliaryTheory.Filtration2.dist_truncation_le hMassOne _ _
      _ = (E.A : ℝ) * dist u₁ vecTwo := MetricCone.dist_smul_smul _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := ZeroEstimates.LevelData.abs_b_sub_le_dist_points E.S.stageFactor (gatherWithCopies F X₀) hv₁ hv₂
  have hNormLe : norm2 (gatherWithCopies F X₀).center2 ≤ norm2 (gatherWithCopies F X₀) := AuxiliaryTheory.Filtration2.norm_truncation_le hMassOne (gatherWithCopies F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have hZPowPos : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.depth6 := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have hMainBound : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hZPowPos]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.depth6 * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : norm2 (gatherWithCopies F X₀).center2 * dist (E.S.stageFactor.nu2 (E.A • u₁)) (E.S.stageFactor.nu2 (E.A • vecTwo)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc norm2 (gatherWithCopies F X₀).center2 * dist (E.S.stageFactor.nu2 (E.A • u₁)) (E.S.stageFactor.nu2 (E.A • vecTwo))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (hNormLe.trans hNormLe2) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hMainBound hBetaPos.le
  have hb' := (abs_le.mp hb).2
  show E.S.stageFactor.b (gatherWithCopies F X₀) (E.S.stageFactor.nu2 (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.stageFactor.b (gatherWithCopies F X₀) (E.S.stageFactor.nu2 (E.A • vecTwo))
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
