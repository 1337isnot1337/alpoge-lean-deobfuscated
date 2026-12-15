/- Reading edition
Proves positivity of the scaling factor, verifies the frame size conditions, and
establishes stabilizer invariance after omitting a copy of weight zero.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scale_factor_pos (E : ZeroDensityData2 L) : (0 : ℝ) < E.A := by
  have hβ := E.g.betaPos
  have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ hZPos).le]
  exact mul_pos hβ hZPos

theorem copy_frame_size_params2 (E : ZeroDensityData2 L) (F : E.CopyFrame) : E.SizeParams F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold ZeroDensityData2.fixedSiteProfile
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (scale_factor_pos E)).2 (F.sigma_le k))
    · exact zero_le_one
  · intro τ j k
    unfold ZeroDensityData2.fixedSiteProfile
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k)) (scale_factor_pos E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold ZeroDensityData2.fixedSiteProfile
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem fixed_by_stabilizer_of_zero_weight (E : ZeroDensityData2 L) (F : E.CopyFrame) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    Invariant2 (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω)) (F.weightedCopySum w) := by
  obtain ⟨-, -, hFCond, -⟩ := nondegenerate_digit_families F
  have hc := copy_frame_size_params2 E F
  have hT : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.width_params_exist, E.hAdmit, hc.2.2.2.1⟩
  refine ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, MetricCone.zero_smul2]
    exact ImportedChain.fixedByStabilizer_zero _
  · refine EquivariantPartitions.fixed_smul ?_ (w i)
    refine (E.ℛ.fix (E.addLiftedResidues F.X (F.coords3 i)) hT F.adm (hFCond i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.coords3 i ω = F.coords3 i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : ResidueVector E.w.D F.q) (b : ResidueVector E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates2

end
