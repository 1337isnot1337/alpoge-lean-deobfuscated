/- Reading edition
Establishes step-function compatibility and within-bounds preservation for
threshold-capped weights, projects sum-indexed shift bounds onto the right component, and
proves the right-shift approximation bound for residual weight stacks.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.S.SumIndexedRightShiftActions
public import P.Zeta.C.CappedExcessProfileBounds
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightThresholdSplit

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem to_bounded_step_cap_eq_min (K : σ → WeightSystem) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (cappedWeights θ K α).toBoundedStep h η = fun m μ => min (boundedStepFamily h η K α m μ) θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, cappedWeights, boundedStepFamily]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem to_bounded_step_eq_sub_const {K P : σ → WeightSystem} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).toBoundedStep h η = fun m μ => boundedStepFamily h η K α m μ - θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, boundedStepFamily]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem within_bounds_cap {K : σ → WeightSystem} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).withinBounds m k₀ k₁) (α : σ) :
    (cappedWeights θ K α).withinBounds m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [cappedWeights]
    exact min_le_min_right θ (ha k hij)
  · simp only [cappedWeights]
    exact (min_le_left _ _).trans (hle j k)
  · simp [cappedWeights, hz j k hj]
  · refine hs j k fun h0 => hjk ?_
    simp [cappedWeights, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_modulus_family_with_log_bounds {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (hLogQUpper4 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have hTPos : 0 < T := by linarith
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hTLeTPowTen : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log hTPos]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have hQAlphaPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have hExpLeCeil : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have hCeilLt : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hLogQLeL : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have hLoLeL : lo ≤ L := le_max_left _ _
  have hLNonneg : 0 ≤ L := le_trans (by linarith) hLogQLeL
  have hOneLeExpL : 1 ≤ Real.exp L := Real.one_le_exp hLNonneg
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [hLogQUpper4 α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log hQAlphaPos, hTLeTPowTen]
      _ ≤ Real.exp L := Real.exp_le_exp.2 hLogQLeL
      _ ≤ _ := hExpLeCeil
  · calc lo ≤ L := hLoLeL
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hExpLeCeil
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hExpLeCeil) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem to_graded_family_cast_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.VanishingWeights sc Q a) : (hab ▸ J : w.VanishingWeights sc Q b).toRationalApproximantFamily.toStructuralData = J.toRationalApproximantFamily.toStructuralData := by
  subst hab
  rfl

private def prodPiEquivSumPi (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem le_right_shift_of_sum_stack {w : ZeroEstimates.Setup2} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, StructuralData w (ZMod (Q s))) (hN : ∀ s (X : SampleDomain → ZMod (Q s)), Uniform2 X → InFixedPolar ((F s).Y X))
    {y : StructuralData w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le liftAdd (StructuralData.stack F) y δ) :
    Le (rightComponentShift (Q := fun i => Q (Sum.inr i)) (P := P)) (StructuralData.stack fun i => F (Sum.inr i)) y δ := by
  classical
  have hBijective : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => rightComponentShift (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [rightComponentShift] at this
      exact add_right_cancel this
    · funext i
      simp [rightComponentShift]
  have hRightActBijective : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (rightComponentShift (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have hActBijective : ∀ d, Function.Bijective fun a => act' a d := fun d => (hBijective d).prodMap (hRightActBijective d)
  have hcomm : ∀ a d, prodPiEquivSumPi Q (act' a d) = liftAdd (prodPiEquivSumPi Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := BalancedActionPullback.le_comap_of_equivariant h (PrimeCoordinates.uniform_fibers_equiv (prodPiEquivSumPi Q)) hActBijective hcomm
  have h3 := le_push_left (actPair := rightComponentShift (Q := fun i => Q (Sum.inr i)) (P := P)) hBijective (fun _ _ => rfl) h2
  have h4 : ControlledApprox (push (comap2 (prodPiEquivSumPi Q) (PrimeCoordinates.uniform_fibers_equiv (prodPiEquivSumPi Q)) (StructuralData.stack F)))
      (StructuralData.stack fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, hUIndep⟩ := exists_nondegenerate_indep (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : Uniform2 (pair2 A U) := nondegenerate_pair_iff.2 ⟨hA, hU, hUIndep.symm⟩
    rw [push_apply_of_nondegenerate_pair _ A U hAU]
    have hIndepAU : Uniform2 fun o => prodPiEquivSumPi Q (pair2 A U o) :=
      Locality.nondegenerate_comp_equiv hAU (prodPiEquivSumPi Q)
    have hZ' := (nondegenerate_family_iff (E := fun s o => prodPiEquivSumPi Q (pair2 A U o) s)).1 hIndepAU
    obtain ⟨K, hK, hmem, hKN⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hZ'.2
      (x := fun s => (F s).Y fun o => prodPiEquivSumPi Q (pair2 A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := boxSum_univ_sum_split hK hmem
    have hL : (StructuralData.stack fun i => F (Sum.inl i)).Y U ∈ K := boxSum_mem_of_flatSubcone hK _ fun i => hmem (Sum.inl i)
    have hFixU := (StructuralData.stack fun i => F (Sum.inl i)).fix U hU
    have hFixA := (StructuralData.stack fun i => F (Sum.inr i)).fix A hA
    have hY : (comap2 (prodPiEquivSumPi Q) (PrimeCoordinates.uniform_fibers_equiv (prodPiEquivSumPi Q)) (StructuralData.stack F)).Y (pair2 A U) =
        (StructuralData.stack fun i => F (Sum.inl i)).Y U ⊞₂ (StructuralData.stack fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, proj_box_eq_of_indep hUIndep (Locality.factors_through_self A) (hKN _ hL) hFixU hFixA, EventMeasure.stabilizer_proj_eq_of_fixed2 hFixA,
      dist_self]
  simpa using le_of_close_left h3 h4

end Helpers

theorem le_residual_stack_right_shift : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → WeightSystem} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s : ℝ} (θ : ℝ≥0) (u : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).withinBounds m k₀ k₁) → (∀ α, (P' α).withinBounds m k₀ k₁) → (∀ α, (P α).withinBounds m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η K α),
      ControlledApprox u (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card σ))) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u lo U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₁ α) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ auxScale / 10 ^ 9 →
    (∀ (moduli4 : σ → ℕ) [∀ i, NeZero (moduli4 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ moduli4 i) →
        (∀ i, lo ≤ Real.log (moduli4 i) ∧ Real.log (moduli4 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.VanishingWeights sc (moduli4 i) (boundedStepFamily h η P i),
          Le rightComponentShift (StructuralData.stack fun i => (J i).toRationalApproximantFamily.toStructuralData) (PrimePowerApproximation.reweightedSumFamily θ qx u)
            ((δ + PrimePowerApproximation.lowDigitSum sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s θ u
    hT _ hSup hK _ hP hParam12 hThetaLeOne hKP _ hcard hUT hlo _ hLt hLogQUpper4 hLogSumLe7 hEvalQ2 _ hQxLower _ hThirdAux _ _ _ _ hValSub4 _ _ _ _ _ _ _ _ _ _ moduli4 _ hQCondition
    rightWeights J
  have hTLeTPowTen : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have hOneLeTPow : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ hOneLeT
  have hQxMulLe : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [hEvalQ2 α]
  have hp : ∀ α m μ, boundedStepFamily h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [boundedStepFamily, WeightSystem.toBoundedStep]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q' α) (boundedStepFamily h η K α)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => min (boundedStepFamily h η K α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => boundedStepFamily h η K α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) ((1 / 2 : ℝ≥0) • boundedStepFamily h η K α)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) ((1 / 2 : ℝ≥0) • (boundedStepFamily h η K α + fun m μ => min (boundedStepFamily h η K α m μ) θ))) ∧
        Nonempty (w.VanishingWeights sc (Q' α) ((1 / 2 : ℝ≥0) • (boundedStepFamily h η K α + fun m μ => boundedStepFamily h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← to_bounded_step_cap_eq_min K θ h η α]
      exact (hSup _ (within_bounds_cap hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← to_bounded_step_eq_sub_const hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [boundedStepFamily]
      rw [← DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.toBoundedStep_scaled]
      exact (hSup _ (DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.withinBounds_scaleProfile_of_le_one (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [boundedStepFamily]
      rw [← DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_capped]
      exact (hSup _ (DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (hK α) (DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [boundedStepFamily]
      rw [← DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_excess]
      exact (hSup _ (DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (hK α) (DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc (qx α) (fun m μ => boundedStepFamily h η K α m μ - θ), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    rw [← to_bounded_step_eq_sub_const hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have hQThreeLeQx : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (hOneLeTPow c)
        _ ≤ q₁' α := hThirdAux α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (hOneLeTPow 10)
        _ ≤ qx α := hQxLower α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (hOneLeTPow 10)
        _ ≤ q α := hEvalQ2 α
    have l1 := Real.log_le_log hq3 hQThreeLeQx
    have hLogLe := Real.log_le_log (hq3.trans_le hQThreeLeQx) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((hLogSumLe7 α).trans l1) (by linarith [hLogQUpper4 α])
  have hA := PrimePowerApproximation.dominates_thresholdLift_split hT hσ hUT hThetaLeOne hParam12 hp hQxMulLe hLogQUpper4 u hex hcell hValSub4
  obtain ⟨QL, hQLSpec2, hQLBound⟩ := exists_modulus_family_with_log_bounds hTLeTPowTen hlo hLogQUpper4
  have hQLResult := hex QL (fun i => (hQLBound i).1) (fun i => ⟨(hQLBound i).2.1, by linarith [(hQLBound i).2.2]⟩)
  have hPe : ∀ i, boundedStepFamily h η P i = fun m μ => boundedStepFamily h η K i m μ - θ := fun i => to_bounded_step_eq_sub_const hKP h η i
  let shiftedJ : ∀ i, w.VanishingWeights sc (moduli4 i) (fun m μ => boundedStepFamily h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.VanishingWeights sc (Sum.elim QL moduli4 s) (Sum.elim (fun α m μ => min (boundedStepFamily h η K α m μ) θ)
      (fun α m μ => boundedStepFamily h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (hQLResult i).2.1.some
    | Sum.inr i => shiftedJ i
  have h1 := hA (Sum.elim QL moduli4)
    (fun s => match s with
      | Sum.inl i => (hQLBound i).1
      | Sum.inr i => hQCondition i)
    (fun s => match s with
      | Sum.inl i => (hQLBound i).2
      | Sum.inr i => rightWeights i) J'
  have hN : ∀ s (X : SampleDomain → ZMod (Sum.elim QL moduli4 s)), Uniform2 X → InFixedPolar ((J' s).toRationalApproximantFamily.toStructuralData.Y X) := by
    intro s X hX
    exact polar_of_firstMoment_eq_zero ((J' s).toRationalApproximantFamily.toStructuralData.mean X hX)
  have h2 := le_right_shift_of_sum_stack (fun s => (J' s).toRationalApproximantFamily.toStructuralData) hN h1
  have hTowEq : (fun i => (J' (Sum.inr i)).toRationalApproximantFamily.toStructuralData) = fun i => (J i).toRationalApproximantFamily.toStructuralData :=
    funext fun i => to_graded_family_cast_weights (hPe i) (J i)
  rw [hTowEq] at h2
  refine le_mono_error2 h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hApproximationLeLevelFour : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  linarith

end ZetaTheory.SieveParams.WeightThresholdSplit
