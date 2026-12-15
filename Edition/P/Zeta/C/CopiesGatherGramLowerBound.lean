/- Reading edition
Lower-bounds the scaled Gram inner product between gathered copy elements and their
shifted counterparts by the scaled squared norm minus an inverse-power error under the
band-approximant hypothesis.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameProfileBounds
public import P.Zeta.R.ReducedModulusAdmissibility
public import P.Zeta.S.SingleCopyGramLowerBound
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.ZeroEstimates.R.RenamedLevelPlaceEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem copies_gather_gram_ge_sq_norm (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm2 F.cutAtSix ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * pairing2 F.cutAtSix (shiftCopiesGather F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := CopyFramePrelims.exists_bound_admissible_extension (L := L)
  obtain ⟨c₂, hc₂⟩ := ExponentBounds.single_copy_gram_ge_sq_norm hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : ZetaTheory.IsAdmissibleExtension E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hFAux := hc₂ E (hE.mono (by omega)) F
  have hXs : Uniform2 (fun ω k' => F.coords3 k' ω) :=
    Locality.nondegenerate_snd_of_pair (E := F.X) (E' := fun ω k' => F.coords3 k' ω) F.exists_uniform_multiplier_of_lifts
  have hCoordsNondegenerate : ∀ k', Uniform2 (F.coords3 k') := (nondegenerate_family_iff (E := F.coords3)).mp hXs |>.1
  have hProfileResult : ∀ a : GaloisWeightFamily L, GaloisWeightFamily.On2 E.g F.m a → ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun a h => ⟨F.hOneLeM6, F.m_le_n, E.g, E.width_params_exist, E.hAdmit, h⟩
  have hPairModel := hProfileResult _ (CopyFramePrelims.bounded_profile_on_y F)
  have hTs := hProfileResult _ (CopyFramePrelims.bounded_profile_on_s F)
  have hGatherSpec : ∀ j, InFixedPolar (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) := fun j => E.ℛ.outputNode _ hPairModel hq₁ (hCoordsNondegenerate j)
  have hGatherFix : ∀ j, Invariant2 (F.coords3 j) (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) := fun j => E.ℛ.fix _ hPairModel hq₁ (hCoordsNondegenerate j)
  have hsN : ∀ j, InFixedPolar (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) := fun j => E.ℛ.outputNode _ hTs hq₁ (hCoordsNondegenerate j)
  have hsF : ∀ j, Invariant2 (F.coords3 j) (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) := fun j => E.ℛ.fix _ hTs hq₁ (hCoordsNondegenerate j)
  have h1 : pairing2 F.cutAtSix (shiftCopiesGather F) =
      ∑ j, pairing2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) :=
    ZetaTheory.RealizationSystem.gram_finset_box_sum hXs _ _ hGatherSpec hsN hGatherFix hsF
  have h2 : norm2 F.cutAtSix ^ 2 = ∑ j, norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 := by
    rw [← MetricCone.inner_self]
    rw [show F.cutAtSix = coneSum Finset.univ fun j => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j) from rfl]
    rw [ZetaTheory.RealizationSystem.gram_finset_box_sum hXs _ _ hGatherSpec hGatherSpec hGatherFix hGatherFix]
    simp only [MetricCone.inner_self]
  have h3 : ∑ j, norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 ≤
      ∑ j, pairing2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hFAux j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hZPowKPos : 0 < E.Z ^ k := pow_pos hZPos k
  have hZPowKappaPos : 0 < E.Z ^ κ := pow_pos hZPos κ
  have hZMulMInvPowLe : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one hZPowKappaPos).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos hBetaPos hZPos))
  have e2 := mul_le_mul_of_nonneg_left hZMulMInvPowLe hBetaPos.le
  nlinarith [e1, e2]

end ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12

end
