/- Reading edition
Proves symmetry, band-disjointness, monotonicity, and stack-commutation lemmas, then
combines band approximants with the main approximation hypothesis to prove controlled
approximation for the dyadic tree family.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.E.ExponentialAndPowerScaleBounds
public import P.Zeta.T.TransferCertificateApproximationAssembly
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.N.NodeCombinationScalingLemmas
public import P.Zeta.B.BoxSumFoldIdentities
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.B.BoxSumAndCrossEnergyLinearity
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.Zeta.A.AdmissibleDataParameterBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.FullBandAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.DefectVanishesOn

section Helpers

variable {w : ZeroEstimates.Setup2}

private theorem controlled_approx_trans {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem controlled_approx_mono {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e) (he : e ≤ e') :
    ControlledApprox y y' e' := fun X hX => (h X hX).trans he

private theorem controlledApprox_symm {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem grid_band_index_unique {g : ExtendedGridPoint} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.schemeTensor i) (h' : μ ∈ g.schemeTensor i') : i = i' := by
  unfold ExtendedGridPoint.schemeTensor at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hLeft, h2'⟩ := h'
  by_contra hNonzero
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.betaPos.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.etaPos.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne hNonzero with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem full_step_profile_le_one (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : Full2.bandIndicatorProfile2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold Full2.bandIndicatorProfile2
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ hNonzero
      have hn : μ ∉ g.schemeTensor i := fun h => hNonzero (grid_band_index_unique h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold Full2.bandIndicatorProfile2
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem isDecreasingProfile_full_step (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    IsDecreasingProfile n (Full2.bandIndicatorProfile2 g f) := by
  refine ⟨fun j => ?_, ⟨1, full_step_profile_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Full2.bandIndicatorProfile2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.schemeTensor i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold Full2.bandIndicatorProfile2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold Full2.bandIndicatorProfile2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem coe_twoFifths_eq {h : ℝ} (hh : 0 < h) : ((twoFifths h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold twoFifths
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem activeBand_lt_K_and_subset_Icc {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (i₀ logTwoSteps i : ℕ)
    (hi : i ∈ activeBandIndices η i₀ logTwoSteps) :
    i < (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).K ∧
      (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).schemeTensor i ⊆ Set.Icc (3 * ((twoFifths h : ℝ≥0) : ℝ)) (4 * ((twoFifths h : ℝ≥0) : ℝ)) := by
  simp only [activeBandIndices, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold DefectVanishesOn.insideCentralWindow at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold ExtendedGridPoint.schemeTensor at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp (i * (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp ((i + 1) * (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [coe_twoFifths_eq hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have hScaledBLe := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem rootNodeWeight_zero (v : ZetaTheory.ProjectiveLineShells.IntegralProjectivePoint) : Full2.rootNodeWeight 0 v = 0 := by
  cases v <;> simp [Full2.rootNodeWeight]

private theorem cast_band_approximant_eq {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.VanishingWeights sc Q a) : ∃ J' : w.VanishingWeights sc Q b, J'.toRationalApproximantFamily.toStructuralData = J.toRationalApproximantFamily.toStructuralData := by
  subst hab
  exact ⟨J, rfl⟩

private theorem controlledApprox_scale_comap_stack {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : isBalancedMap f) (F : ∀ α, StructuralData w (Γ α)) :
    ControlledApprox (cutOutInWeight θ (comap2 f hf (StructuralData.stack F))) (comap2 f hf (StructuralData.stack fun α => cutOutInWeight θ (F α))) 0 := by
  intro X hX
  have hU := nondegenerate_comp_balanced hf X hX
  have key := zeroSet_stack_comm θ F (fun o => f (X o)) hU
  show dist ((cutOutInWeight θ (StructuralData.stack F)).Y fun o => f (X o)) ((StructuralData.stack fun α => cutOutInWeight θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem controlledApprox_unflatten_smul_stack {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), StructuralData w (ZMod (q α))) :
    ControlledApprox (comap2 (GradedFlag.splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv q))
        (StructuralData.stack fun φ => StructuralData.smul c (StructuralData.stack fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (StructuralData.smul c (StructuralData.stack F)) 0 := by
  intro X hX
  have h0 := (ControlledApprox.smul c (Full2.NodeCombination.stack_split_reindex_approx F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (PrimePowerApproximation.BoxSumLinearity.smul_box_sum _ _ c).symm

end Helpers

theorem controlledApprox_dyadic_tree_family (hH : ZeroEstimates.BandApproximantExists) (hT : MainApproximation) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.VanishingWeights sc q (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps)
      fun i => if i ∈ activeBandIndices η i₀ logTwoSteps then m else 0),
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (2 ^ e) ((bandBlockWeight η m α.2).toBoundedStep h η),
      ControlledApprox (cutOutInWeight (5 * m : ℝ≥0) (combineNodes (twoFifths h) (κ * ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          GradedFlag.pushNodeFamily (fun _ : CoordIndex2 κ m => 2 ^ e) v 0 (GradedFlag.weightedStackFamily (Q := fun _ : CoordIndex2 κ m => q) 0 fun α => J₀ α.1)))
        (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
  obtain ⟨c₀, hCZero⟩ := Full2.exists_threshold_scaled_stack_approx hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨auxModel, cf, hM⟩ := hCZero ce hce (⌈A⌉₊ + 1)
  refine ⟨auxModel, fun C hC => ?_⟩
  obtain ⟨c', hThreshold⟩ := DefectVanishesOn.exists_const_for_balance_and_scale c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS i₀ hi₀ hi₀' e q _ he1 hEAux hq hlq J₀ J
  have hThresholdLeMax : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have hCfLeMax : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCeilTermLeMax : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.theta_ge_hundred
  have hThetaPos : 0 < Θ := by linarith
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  have hThetaPowLeT : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ hOneLeTheta hk).trans hS.hThetaPowBound
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.hTwoLeN2; omega) hS.scale9.scaled_linear_term_le_fourth_pow
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨hOneLeK, hAuxBound, hnm, hq', hTLeVarpi, hVarpiUpper, hROneUpper, hCf⟩ := AdmissibleBounds2.admissible_param_bounds hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, hOneLeK⟩⟩
  have hIndexEtaLe : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) hLogThetaNonneg
    linarith
  obtain ⟨hBalance, hValid, hBetaMem⟩ := hThreshold ce B x sc h η Θ hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps
    (SieveParams.IndexSize.scaleParameters_mono hx hThresholdLeMax hS.scale9) hce hS.prime_power_scale_of_bounds hS.theta_ge_hundred (hThetaPowLeT c' hThresholdLeMax) hS.hInvEtaLeTheta hIndexEtaLe hS.hKTwoEq
  have hOneLeBeta : 1 ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β := (one_le_pow₀ hOneLeT).trans hValid.2.2.1
  have hOneLeBetaMulT : 1 ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hWideScale : GridParameters cf sc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) sc.T := ZeroEstimates.GridParameters.antitone_exponent2 hValid hOneLeT (le_max_right _ _)
  have hBetaTPowLeG5 : ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaMulT (le_max_right C cf)).trans hBetaMem
  have hGPowLeLambda : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG hCfLeMax).trans hS.scale9.lambdaLower
  have hBetaPos : 0 < (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β := (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).betaPos
  have hBetaLeH : (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have hLogBetaMulTLeTheta : Real.log ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos hBetaPos (by linarith)) (mul_le_mul_of_nonneg_right hBetaLeH (by linarith))).trans hS.hLogHTLeTheta
  have hEtaLeTenth2 : (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.eta_le_one_div_fifty]
  have hCeilLeIndex : ⌈(auxModel : ℝ) * Real.log Θ / (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (auxModel : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hLogThetaNonneg) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).η⌉₊ ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + logTwoSteps
    rw [hS.hKTwoEq]
  have hScaleEq9 : ((twoFifths h : ℝ≥0) : ℝ) = 2 / 5 * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp (i₀ * (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [coe_twoFifths_eq hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hCeilMulGSqLeGFourth : ((⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hOneLeK)) hROneUpper
  have hLogSumLeTPow : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have hQLower : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have hProductLeTwoPow : (auxModel : ℝ) ^ m * sc.Y ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf auxModel cf (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β hC hCfLeMax hBetaPos hBetaLeH
  have hJt : ∀ α : CoordIndex2 κ m, ∃ weightFamily : w.VanishingWeights sc (2 ^ e) (Full2.linearDecayProfile (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) (activeBandIndices η i₀ logTwoSteps) m α.2),
      weightFamily.toRationalApproximantFamily.toStructuralData = (J α).toRationalApproximantFamily.toStructuralData := fun α =>
    cast_band_approximant_eq (bandBlockWeight_step_eq_full_ramp hS.hh hS.hη hS.eta_le_one_div_fifty hS.m_pos i₀ logTwoSteps hS.hKTwoEq α.2) (J α)
  choose J' hJ' using hJt
  have hForAllPhi : ∀ φ : Fin κ, ControlledApprox (cutOutInWeight (5 * m : ℝ≥0)
      (Full2.singleWeightNodeFamily m 0 (J₀ φ) (2 ^ e) (twoFifths h) ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊))
      (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toRationalApproximantFamily.toStructuralData))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) hBalance hWideScale hBetaTPowLeG5 hS.prime_power_scale_of_bounds hGPowLeLambda hS.scale9.eEq Θ m hS.m_pos hS.mLeN hS.hmLeTheta2 hS.theta_ge_hundred
      (hThetaPowLeT cf hCfLeMax) hS.hNLogYLeTheta hLogBetaMulTLeTheta hEtaLeTenth2 (twoFifths h) i₀ hCeilLeIndex hK hScaleEq9 (activeBandIndices η i₀ logTwoSteps) m le_rfl hS.mLeN
      (fun i hi => activeBand_lt_K_and_subset_Icc hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps i hi) ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) hCeilMulGSqLeGFourth
      q (2 ^ e) ⟨e, rfl⟩ hQLower hLogSumLeTPow hProductLeTwoPow (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have hFullEstimate := (Full2.combineNodes_controlled_approx (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ activeBandIndices η i₀ logTwoSteps then m else 0) hS.prime_power_scale_of_bounds
    (fun _ => isDecreasingProfile_full_step (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) fun i => by split_ifs <;> [exact hS.mLeN; exact Nat.zero_le _])
    (fun _ => full_step_profile_le_one (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) hLogSumLeTPow
    (by push_cast; exact hq') (ϖ := twoFifths h) hTLeVarpi hVarpiUpper (R' := ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [rootNodeWeight_zero] at hFullEstimate
  have h2 := ControlledApprox.cutOutInWeight (5 * m : ℝ≥0) hFullEstimate
  have h3 := controlledApprox_scale_comap_stack (5 * m : ℝ≥0) (GradedFlag.splitByRowEquiv fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => Full2.singleWeightNodeFamily m 0 (J₀ φ) (2 ^ e) (twoFifths h) ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := ControlledApprox.comap2 (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (ControlledApprox.stack hForAllPhi)
  have h5 := controlledApprox_unflatten_smul_stack (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toRationalApproximantFamily.toStructuralData)
  refine controlled_approx_mono (controlled_approx_trans (controlled_approx_trans (controlled_approx_trans h2 h3) h4) h5) ?_
  show PrimePowerApproximation.lowDigitSum sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hThetaPos _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add hThetaPos, Real.rpow_neg_one, div_eq_mul_inv]
  have hThetaDivLeHundredth : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.theta_ge_hundred
  have hThetaQuotientNonneg : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le hThetaPos.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hThetaPos _).le
  have hLowDigitSumLe : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold PrimePowerApproximation.lowDigitSum
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have hScaledCeilLeMax : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast hCeilTermLeMax
    have hThetaPowPos : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos hThetaPos _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hThetaPowPos _) (Real.rpow_le_rpow hThetaPowPos.le hS.hThetaPowBound (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le, Real.rpow_neg hThetaPos.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast hOneLeK)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (CoordIndex2 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left hThetaQuotientNonneg hs1
  have hSqrtKappaMulLe := mul_le_mul_of_nonneg_left hThetaDivLeHundredth (Real.sqrt_nonneg (κ : ℝ))
  have hThetaNegPowMulLe := mul_le_mul_of_nonneg_left hss hy0.le
  have hSqrtKappaMulPowNonneg : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hSqrtKappaMulDiv : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end ZetaTheory.Base.FullBandAssembly
