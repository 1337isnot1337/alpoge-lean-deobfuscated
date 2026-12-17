/- Reading edition
Shows that shifting the base variable by any copy leaves the pairing value unchanged.
The stated lower bound follows with an inverse power error term as slack. The band
approximant hypothesis and the copy-count bound are not used in the proof.
-/

module
public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameShiftedVariableNondegeneracy
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.H.HeightTransferSiteEquivariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_b_copy_shifted_gather (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero F.y F.q (reindex2 F j)) (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q (reindex2 F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := AuxiliaryTheory.PrimeCoordinates.Uniform2.conj F.exists_uniform_multiplier_of_lifts (nondegenerate_shifted_with_copies F j)
  have hReindex : rename2 g F.X = reindex2 F j := congrArg (fun Z : SampleDomain → _ => fun ω => (Z ω).1) hg
  have hX : Uniform2 F.X := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun ω k => F.coords3 k ω) F.exists_uniform_multiplier_of_lifts
  have hy : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.y :=
    ⟨F.hOneLeM6, F.m_le_n, E.g, E.width_params_exist, E.hAdmit, SliceDecomposition.hMapLevels (E := E) fun τ j' => by
      unfold singleDepth
      split_ifs
      exacts [F.stage_identity.trans F.r_le, Nat.zero_le _]⟩
  have hz : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.fixedSiteWeight :=
    ⟨F.hOneLeM6, F.m_le_n, E.g, E.width_params_exist, E.hAdmit,
      FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E
        (fun τ j' k' => FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k'' => F.sigma_le k'') τ j' k')
        (fun τ j' k' => FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j' k')
        (fun τ j' k' hk => FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (le_trans F.r_le hk) τ j')⟩
  have hGatherEq : E.ℛ.evalOrZero F.y F.q (reindex2 F j) = g • F.baseGather := by
    rw [← hReindex]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have hGatherSmul : E.ℛ.evalOrZero F.fixedSiteWeight F.q (reindex2 F j) = g • E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X := by
    rw [← hReindex]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have hEquivariant : ∀ u : E.w.W.M.F, E.embedScaled (g • u) = g • E.embedScaled u := by
    intro u
    unfold ZeroDensityData2.embedScaled
    rw [← smul_comm g E.A u]
    exact ImportedHeightTransferSite.nu_action (S := E.S) g _
  rw [hGatherEq, hGatherSmul, hEquivariant, ImportedHeightTransferSite.pairing_action_invariant (S := E.S)]
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.hundred_le) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.betaPos.le (inv_nonneg.mpr hZPowNonneg)
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
