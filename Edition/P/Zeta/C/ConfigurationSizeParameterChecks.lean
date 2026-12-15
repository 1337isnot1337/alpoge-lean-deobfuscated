/- Reading edition
Verifies the size and admissibility hypotheses for each profile attached to a
configuration, elementary positivity and divisibility bounds for the moduli, and a pairing
inequality between the configuration's reference vectors.
-/

module

public import P.Zeta.C.CopyFrameDefinitions
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.ScaleParameterNumericBounds
public import P.Zeta.S.StabilizerFixedSetPairRelation
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.ZeroEstimates.S.SelectorSlotConeNormApproximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CopyFrame
variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

theorem site_lt_target_index : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hi := F.hIndexLt4
  have hq : 1 ≤ (E.index7 - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.index7 - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.index7 - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem amplitude_pos : (0 : ℝ) < E.A := by
  have hβ := E.g.betaPos
  have hDataZ : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ hDataZ).le]
  exact mul_pos hβ hDataZ

theorem sizeParams_lower_profile : E.SizeParams F.m F.y F.q :=
  ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, SliceDecomposition.hMapLevels E (fun τ j => by
    unfold singleDepth; split_ifs <;> [exact F.stage_identity.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem sizeParams_upper_profile : E.SizeParams F.m F.s F.q :=
  ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, SliceDecomposition.hMapLevels E (fun τ j => by
    have h := F.site_lt_target_index
    simp only [singleDepth, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.stage_identity.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem sizeParams_site_profile : E.SizeParams F.m F.exceptionRateNNReal F.q := by
  refine ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold singleSiteProfile
    split_ifs
    · have hA : (0 : ℝ) < E.A := amplitude_pos
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.sigma_le k)
    · exact zero_le_one
  · intro τ j k
    unfold singleSiteProfile
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k)) amplitude_pos.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold singleSiteProfile
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem one_le_upsilon : 1 ≤ E.Υ := by
  have h5 := E.primeBound
  have hP : 0 < E.P := by unfold ZeroDensityData2.P; omega
  exact Nat.one_le_pow _ _ hP

theorem modulus_le_top2 : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (one_le_upsilon (E := E))) h
  · exact h.le

theorem admissible_second_modulus : E.AdmissibleModulus F.m 0 F.q₁ := by
  have hU := one_le_upsilon (E := E)
  have h4 := F.side.1
  have hSideBound := F.side.2.1
  have hUpsilonCubeLeQOne : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.primeBound; unfold ZeroDensityData2.P; omega))
      _ ≤ F.q := hSideBound
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hQLtQOneSuccMulUpsilon : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have hUpsilonCube : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast hUpsilonCubeLeQOne
    have hOneLeUpsilonReal : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one hOneLeUpsilonReal 3]
    · rcases Nat.eq_or_lt_of_le hU with hOneEqUpsilon | hScaledSum4
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← hOneEqUpsilon, Nat.div_one]
        have : U = 1 := by simp [U, ← hOneEqUpsilon]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have hTwoLeUpsilon : 2 ≤ E.Υ := hScaledSum4
        have hTwoLeU : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast hTwoLeUpsilon
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hTwoLeU hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hUpsilonCubeLeQOne
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.modulus_le_top2

theorem second_modulus_le_top : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.modulus_le_top2

end CopyFrame

section
open CopyFrame

theorem pairing_diff_le_shift_add_error : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.embedScaled F.p) - E.S.b F.cutAtSix (E.embedScaled F.p) ≤
        E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := isFlatAt_boxSum_gather_partition (L := L) κ
  obtain ⟨c2, h2⟩ := Moduli.sizeParams_of_admissible_le_top (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have hWithinBoundsCOne : E.withinBounds c1 := hE.mono (by omega)
  have hWithinBoundsCTwo : E.withinBounds c2 := hE.mono (by omega)
  have hy₁ : E.SizeParams F.m F.y F.q₁ := h2 E hWithinBoundsCTwo F.m 0 F.q F.q₁ F.y F.sizeParams_lower_profile F.admissible_second_modulus F.second_modulus_le_top
  have hs₁ : E.SizeParams F.m F.s F.q₁ := h2 E hWithinBoundsCTwo F.m 0 F.q F.q₁ F.s F.sizeParams_upper_profile F.admissible_second_modulus F.second_modulus_le_top
  obtain ⟨hX, hXs, -⟩ := (nondegenerate_pair_iff (E := F.X) (E' := fun ω k => F.coords3 k ω)).1 F.exists_uniform_multiplier_of_lifts
  obtain ⟨hEachNondegenerate, -⟩ := (nondegenerate_family_iff (E := F.coords3)).1 hXs
  have hSizeImpliesShiftChain : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams F.m a q → ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hBoxSumOfSizeParams : ∀ a : GaloisWeightFamily L, E.SizeParams F.m a F.q₁ →
      Small2 E.w.toExt E.sc.T (coneSum Finset.univ fun j => E.ℛ.evalOrZero a F.q₁ (F.coords3 j)) := by
    intro a ha
    have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.hundred_le]) _
    have := (h1 E hWithinBoundsCOne (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.coords3 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using hZPowNonneg) (fun _ => ha) hEachNondegenerate
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, ZeroEstimates.Field.Quantitative2.PlainLimit.ConeEstimates2.ScaleEstimates7.finsetBoxSum_empty3, one_smul] using this
  have hfix : ∀ a : GaloisWeightFamily L, E.SizeParams F.m a F.q₁ →
      Invariant2 (fun ω j => F.coords3 j ω) (coneSum Finset.univ fun j => E.ℛ.evalOrZero a F.q₁ (F.coords3 j)) := fun a ha =>
    RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hXs _ (fun j => E.ℛ.outputNode (F.coords3 j) (hSizeImpliesShiftChain ha) ha.2.2.2.2 (hEachNondegenerate j))
      (fun j => E.ℛ.fix (F.coords3 j) (hSizeImpliesShiftChain ha) ha.2.2.2.2 (hEachNondegenerate j))
  have hmem : (F.baseGather, E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) ∈ gatheredPairSet E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.exceptionRateNNReal, F.X, F.hOneLeM6, F.m_le_n, F.sizeParams_lower_profile.2.2.2.1, F.sizeParams_site_profile.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : IsSeparatedSupport E.w.toLocalExpansionData.toExt {F.baseGather, E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X}
      {F.cutAtSix, coneSum Finset.univ fun j => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)} := by
    refine ImportedHeightTransferSite.fixedByStabilizer_pair_relation F.exists_uniform_multiplier_of_lifts ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (hSizeImpliesShiftChain F.sizeParams_lower_profile) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (hSizeImpliesShiftChain F.sizeParams_site_profile) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.embedScaled F.p) ≤ E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X)) +
      E.S.b F.cutAtSix (E.embedScaled F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (hBoxSumOfSizeParams F.y hy₁) (hBoxSumOfSizeParams F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, hWithinBoundsTail⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have hDataZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
    have hZPos2 : 0 < E.Z := by linarith
    have hβ := E.g.betaPos
    have hOneLeZPowSucc : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ hDataZ
    have hOneLeT : 1 ≤ E.sc.T := hOneLeZPowSucc.trans hZT
    have hZPowSuccLeTPowSucc : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ hOneLeT (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := hWithinBoundsTail.trans (inv_anti₀ (pow_pos hZPos2 _) hZPowSuccLeTPowSucc)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZPos2).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ hZPos2).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end ZetaTheory.ZeroDensityData2

end
