/- Reading edition
Under commutative algebra hypotheses on normal domains and regular sequences, constructs
good level structures for genus at least two, shows their type is inhabited, and assembles
the resulting global statement.
-/

module
public import P.AbelianHeights.R.RegularSequenceChartConstructionPart2
public import P.AbelianHeights.T.ThetaBoundaryPrimeHeightBoundPart2
public import P.AbelianHeights.R.RegularPairOfThetaCharacteristicsPart2
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem exists_good_level_model (hN : Growth4.WeightedNormalizationPresentation) (hN2 : Growth4.RegularElementInSpan)
    (hB : Growth4.IntegralExtensionHeightTwo) (hGenericPair2 : Growth4.GenericRegularPair) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : IsAdmissibleThetaLevel g c M) (hF : ∀ g' ≤ g, thetaJacobianProperties g' M) : ∃ T : ThetaConeRealization g M, T.IsAdmissible7 := by
  obtain ⟨hfin, hFCond, hgr, -, hFProp⟩ := hF g le_rfl
  have hLF := radical_membership_of_admissible_level hL hF
  obtain ⟨P⟩ := nonempty_normal_theta_presentation hN hfin hgr
  obtain ⟨σ₀, n₂, witness, hn₂, h₀, h₂', hreg⟩ :=
    P.exists_regular_pair_of_height_ge_two hN2 hLF (NormalThetaPresentation.prime_height_ge_two_of_admissible hB hg hL hF P)
  exact P.exists_good_presentation hGenericPair2 hL.scaled_adjoint_product_nonneg hL.four_dvd hfin hFCond hFProp hLF σ₀ n₂ witness hn₂ h₀ h₂' hreg

theorem level_model_nonempty (hN : Growth4.WeightedNormalizationPresentation) (hN2 : Growth4.RegularElementInSpan)
    (hB : Growth4.IntegralExtensionHeightTwo) (hGenericPair2 : Growth4.GenericRegularPair) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : IsAdmissibleThetaLevel g c M) (hF : ∀ g' ≤ g, thetaJacobianProperties g' M) : Nonempty (ThetaConeRealization g M) :=
  let ⟨T, _⟩ := exists_good_level_model hN hN2 hB hGenericPair2 hg hL hF
  ⟨T⟩

theorem level_model_assembly (hN : Growth4.WeightedNormalizationPresentation) (hN2 : Growth4.RegularElementInSpan)
    (hB : Growth4.IntegralExtensionHeightTwo) (hGenericPair2 : Growth4.GenericRegularPair) (hr : UniformThetaChartReduction) (hf : eventualThetaJacobianProperties) :
    EventualThetaConeRealization := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := exists_eventually_admissible_level hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine level_model_nonempty hN hN2 hB hGenericPair2 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end ArithmeticCore.AbelianHeights2
