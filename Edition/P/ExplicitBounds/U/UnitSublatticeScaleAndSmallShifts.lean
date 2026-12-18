/- Reading edition
Establishes an arithmetic error-budget bound and pointwise locality and renaming-commutation
identities to prove the scale-compatibility and small-shift properties for the unit sublattice.
Names left unchanged: `hErrorEq` binds a level equation in one proof and a chain spacing
equation in another. `gTransfer` and `gShear` bind renaming group elements, not
numeric multipliers.
-/

import P.ExplicitBounds.E.ExtendedWeightGramComparison
import P.ExplicitBounds.P.PrimeChainTransferBounds
import P.ExplicitBounds.M.MultiShearRenamingAndInvariance

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem stepScale_error_budget_le (h : K.ScaleInequalities) {ℓ N X₀ extra : ℝ} (hN : 1 ≤ N)
    (hEllLe : ℓ ≤ K.chainSpacing) (hXNonneg : 0 ≤ X₀)
    (hSpacingBound : K.chainSpacing * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / 2) (hExtraNonneg : 0 ≤ extra)
    (hExtraLe : extra ≤ N * (K.Q * K.lambdaScale)) :
    ℓ * (N * K.levelLambdaDivPow 50 * X₀ + K.levelLambdaDivPow 60 * (extra + 2 * (N * K.levelLambdaDivPow 50)) + 1) ≤
      N * ((K.levelLambdaDivPow 9 - 2 * K.levelLambdaDivPow 10) * K.lambdaScale * K.J) := by
  have hParamLower := h.j_pos
  have hLamBound := h.lambda_pos
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.lambdaScale * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have hQPowScaleEq : (K.Q : ℝ) ^ 8 * K.levelLambdaDivPow 50 = K.levelLambdaDivPow 42 := h.q_pow_mul_scaled_lambda rfl
  have hErrorEq : (K.Q : ℝ) ^ 31 * K.levelLambdaDivPow 73 = K.levelLambdaDivPow 42 := h.q_pow_mul_scaled_lambda rfl
  have eL : K.chainSpacing * K.levelLambdaDivPow 60 = K.levelLambdaDivPow 73 * K.J := K.chain_spacing_mul_scaled_lambda 60
  have hScaleFiftyNonneg := (h.scaled_lambda_pos 50).le
  have hScaleSixtyNonneg := (h.scaled_lambda_pos 60).le
  have b₁ : ℓ * (N * K.levelLambdaDivPow 50 * X₀) ≤ K.levelLambdaDivPow 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hEllLe hXNonneg).trans hSpacingBound
    calc ℓ * (N * K.levelLambdaDivPow 50 * X₀) = N * K.levelLambdaDivPow 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.levelLambdaDivPow 50 * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hNNonneg hScaleFiftyNonneg)
      _ = K.levelLambdaDivPow 42 * P / 2 := by rw [← hQPowScaleEq]; ring
  have b₂ : ℓ * (K.levelLambdaDivPow 60 * (extra + 2 * (N * K.levelLambdaDivPow 50))) ≤ K.levelLambdaDivPow 42 * P := by
    have hScaleLe3 : K.levelLambdaDivPow 50 ≤ K.lambdaScale := K.scaled_lambda_zero ▸ h.scaled_lambda_antitone (by norm_num)
    have hQAddTwoLePow : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.hundred_mul_q_pow_le_real (i := 1) (j := 31) (by norm_num)
      linarith [h.one_le_q_real, pow_one (K.Q : ℝ)]
    calc ℓ * (K.levelLambdaDivPow 60 * (extra + 2 * (N * K.levelLambdaDivPow 50)))
        ≤ K.chainSpacing * (K.levelLambdaDivPow 60 * (N * (K.Q * K.lambdaScale) + 2 * (N * K.lambdaScale))) :=
          mul_le_mul hEllLe (mul_le_mul_of_nonneg_left (by nlinarith) hScaleSixtyNonneg)
            (mul_nonneg hScaleSixtyNonneg (add_nonneg hExtraNonneg (mul_nonneg zero_le_two (mul_nonneg hNNonneg hScaleFiftyNonneg))))
            h.chain_spacing_pos.le
      _ = K.levelLambdaDivPow 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.lambdaScale) * eL
      _ ≤ K.levelLambdaDivPow 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQAddTwoLePow (h.scaled_lambda_pos 73).le) hP0
      _ = K.levelLambdaDivPow 42 * P := by rw [← hErrorEq]; ring
  have b₃ : ℓ ≤ K.levelLambdaDivPow 42 * P := by
    have hScaleLeJ : K.chainSpacing ≤ K.J := div_le_self hParamLower.le (h.one_le_q_pow_real 13)
    have h1 : 1 ≤ K.levelLambdaDivPow 42 * N * K.lambdaScale :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_scaled_lambda (by norm_num)) hN) h.one_le_lambda
    calc ℓ ≤ K.J := hEllLe.trans hScaleLeJ
      _ ≤ K.levelLambdaDivPow 42 * N * K.lambdaScale * K.J := le_mul_of_one_le_left hParamLower.le h1
      _ = K.levelLambdaDivPow 42 * P := by ring
  have hm : 2 * K.levelLambdaDivPow 10 + 3 * K.levelLambdaDivPow 42 ≤ K.levelLambdaDivPow 9 := by
    have c₁ := h.hundred_mul_scaled_lambda_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_scaled_lambda_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.scaled_lambda_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.scaled_lambda_pos 10, h.scaled_lambda_pos 42]
  have hMulPLe := mul_le_mul_of_nonneg_right hm hP0
  have hScaleMulPNonneg := mul_nonneg (h.scaled_lambda_pos 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem loc_comp_fin_tuple {σ : Type} [Finite σ] (Z : σ → IntRandomVariable) (hDataZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (PrimeCoordinates.Loc.stack hDataZ).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem shearCoordinates_apply_pointwise (z : ι → ℤ) (E : PairedCoordinateIndex dep → IntRandomVariable) (α : PairedCoordinateIndex dep) (ω : SampleDomain) :
    G.shearCoordinates dep z E α ω = G.shearCoordinates dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem shearCoordinates_eq_pointwise (z : ι → ℤ) (E : PairedCoordinateIndex dep → IntRandomVariable) :
    G.shearCoordinates dep z E = fun α ω => G.shearCoordinates dep z (fun α' => E α' ω) α :=
  funext₂ (shearCoordinates_apply_pointwise z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem renameFamily_shearCoordinates (g : finiteRenamingGroup) (z : ι → ℤ) (E : PairedCoordinateIndex dep → IntRandomVariable) :
    renameFamily g (G.shearCoordinates dep z E) = G.shearCoordinates dep z (renameFamily g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

theorem unitSublattice_scale_compat (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    hasWeightedLowerBound K q (R.scaledBasePoint q m) R.endpointFrame (extendedFrameSize K dep ∘ endpointIndex K dep τ) := by
  intro N s t y hN hst hy
  have hLogQNonneg := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg hLogQNonneg
  have hEllLe : (m : ℝ) * Real.log (q : ℕ) ≤ K.chainSpacing := hg.hi.trans (by linarith [h.scaleWidthBound.1])
  obtain ⟨a, haLower, hAUpper, haBound2, hASpec⟩ :=
    exists_extended_wt_gram_lower_bound h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.representsWeights R.Z a y (N * K.levelLambdaDivPow 50) 10 (K.Q ^ 10) :=
    hy.extend_by_zero h (embed_injective hs) haLower hAUpper
  have hCoordEstimate := (K.frame_conditions_of_size_bounds h (Z' := R.Z) 1 R.hCoordFamily (fun x =>
      (scaleAt_mem_sizes_and_ge_base h x).2)
    (card_indexTypes_le_pow h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_q_pow_le_nat (i := 10) (j := 59) (by norm_num)
    have := h.one_le_q_pow_nat 10
    omega
  have hip := (abs_le.1 (hya.distance_gram_and_norm_bounds h hCoordEstimate R.baseRepresents le_rfl (by norm_num) hc).2.1).1
  have hPlaceAux := ((A.pl q).inner_le_busemann y ((m : ℝ≥0) • R.y₀)).1
  rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hPlaceAux
  have hLevelEstimate := stepScale_error_budget_le h (Nat.one_le_cast.2 hN) hEllLe (X₀ := TowerApproximation2.coefficientDistance K.level
      (baseWeight2 K dep τ) 0)
    (Real.sqrt_nonneg _) (chainSpacing_mul_gramNorm_baseWeight2_le h hs) (extra := TowerApproximation2.coefficientDistance
        K.level a 0)
    (Real.sqrt_nonneg _) haBound2
  have := mul_le_mul_of_nonneg_left hPlaceAux hLogQNonneg
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold ChainFrame.scaledBasePoint
  linarith

theorem unitSublattice_small_shifts (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    hasSmallShiftMoves K q (fun l => m * chainLength2 K τ l) (R.scaledBasePoint q m) R.endpointFrame := by
  obtain ⟨-, -, -, -, hEval, -, -, -, -, hDisagreeRename, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hDisagreeSymm,
    hDisagreeTrans, -, -, -, -, -⟩ := coupling_laws_hold
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨gTransfer, hTransferApprox, hTransferDist⟩ := hg.has_transfer_move h hs
  have hDataZ : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hπ := h.pi_lower_bounds.1
  have hFalseSlotMap : separatedShearIndices (fun β : WittCoordinateIndex dep => (.inr (β, false) : ExtendedFrameIndex K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have hPairs : ∀ β : WittCoordinateIndex dep, |((y (G.WittCoordinateIndex.slot β) : ℤ) : ℝ)| *
      Real.exp (extendedFrameSize K dep (.inr (β, true)) + K.scaleSq) ≤
        Real.exp (extendedFrameSize K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.WittCoordinateIndex.slot β) : ℤ) : ℝ)| * Real.exp (K.scaleSq + K.scaleSq)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.scaleSq + K.scaleSq) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.scaleSq) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.chainStart := Real.exp_le_exp.2 h.scaleWidthBound.2.2.2.1
  obtain ⟨gShear, hShearApprox⟩ := h.exists_renaming_approx_multiShear (fun β =>
      y (G.WittCoordinateIndex.slot β)) hFalseSlotMap
    hs.cardLe R.hCoordFamily hPairs
  change FamilyDisagreementBound _ (transformFrame (initialShear K dep y) R.Z) _ at hShearApprox
  have hBaseApprox : FamilyDisagreementBound (renameFamily gShear (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := hEval _ _ _ hShearApprox fun (x : ChainPosition K dep) v => v (.inl x)
    simp only [transformFrame, baseShear_inl] at this
    exact this
  have hSmulDistBound : dist (gShear • R.scaledBasePoint q m) (R.scaledBasePoint q m) ≤ m * (3 * K.levelLambdaDivPow 60) :=
    hg.base_point_displacement_le h hs gShear (hBaseApprox.trans (by linarith))
  refine ⟨gTransfer⁻¹ * gShear * gTransfer, ?_, ?_⟩
  ·
    set Λ := R.scaledBasePoint q m
    have hdist : dist ((gTransfer⁻¹ * gShear * gTransfer) • Λ) Λ ≤ 2 * dist (gTransfer • Λ) Λ +
        dist (gShear • Λ) Λ := by
      calc dist ((gTransfer⁻¹ * gShear * gTransfer) • Λ) Λ = dist (gShear • gTransfer • Λ) (gTransfer • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul gTransfer, smul_inv_smul]
        _ ≤ dist (gShear • gTransfer • Λ) (gShear • Λ) + dist (gShear • Λ) Λ + dist Λ (gTransfer • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (gTransfer • Λ) Λ + dist (gShear • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have hMLogQLeScale : (m : ℝ) * Real.log (q : ℕ) ≤ K.chainSpacing :=
      hg.hi.trans (by linarith [h.scaleWidthBound.1])
    have hScaleProductEq : K.chainSpacing * ((K.Q : ℝ) ^ 2 * K.lambdaScale) = K.levelLambdaDivPow 11 * K.J := by
      have h1 := K.chain_spacing_mul_scaled_lambda 0
      have h2 : (K.Q : ℝ) ^ 2 * K.levelLambdaDivPow 13 = K.levelLambdaDivPow 11 := h.q_pow_mul_scaled_lambda rfl
      rw [K.scaled_lambda_zero] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have hErrorEq := K.chain_spacing_mul_scaled_lambda 60
    have hScaleSeventyThreeLeEleven : K.levelLambdaDivPow 73 ≤ K.levelLambdaDivPow 11 := h.scaled_lambda_antitone (by norm_num)
    have hHundredScaleLeTen : 100 * K.levelLambdaDivPow 11 ≤ K.levelLambdaDivPow 10 := h.hundred_mul_scaled_lambda_le (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lambdaScale) + 3 * K.levelLambdaDivPow 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.q_pow_pos 2).le h.lambda_pos.le))
        (mul_nonneg (by norm_num) (h.scaled_lambda_pos 60).le)
    calc Real.log (q : ℕ) * dist ((gTransfer⁻¹ * gShear * gTransfer) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lambdaScale)) +
            m * (3 * K.levelLambdaDivPow 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lambdaScale) + 3 * K.levelLambdaDivPow 60) := by
          ring
      _ ≤ K.chainSpacing * (4 * ((K.Q : ℝ) ^ 2 * K.lambdaScale) + 3 * K.levelLambdaDivPow 60) :=
          mul_le_mul_of_nonneg_right hMLogQLeScale hB
      _ = (4 * K.levelLambdaDivPow 11 + 3 * K.levelLambdaDivPow 73) * K.J := by
          linear_combination 4 * hScaleProductEq + 3 * hErrorEq
      _ ≤ K.levelLambdaDivPow 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.scaled_lambda_pos 11]) h.j_pos.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have hTranslatedApprox : FamilyDisagreementBound (renameFamily gTransfer R.endpointFrame)
        (fun α ω => chainPrefixTransform K dep τ u (fun α' => R.Z α' ω) (endpointIndex K dep τ α)) (K.π / 4) :=
      hEval _ _ _ hTransferApprox fun α v => v (endpointIndex K dep τ α)
    have hScaledBaseLocal : ∀ α, Loc (renameFamily gTransfer R.endpointFrame α) := fun α => (hDataZ _).rename2 gTransfer
    have hTranslatedLocal : ∀ α, Loc ((fun α ω => chainPrefixTransform K dep τ u (fun α' => R.Z α' ω)
        (endpointIndex K dep τ α) : PairedCoordinateIndex dep → IntRandomVariable) α) :=
      fun α => loc_comp_fin_tuple R.Z hDataZ fun v => chainPrefixTransform K dep τ u v (endpointIndex K dep τ α)
    have E2 := hDisagreeRename _ _ _ gShear hScaledBaseLocal hTranslatedLocal hTranslatedApprox
    have hScaledTranslatedApprox : FamilyDisagreementBound (renameFamily gShear
        fun α ω => chainPrefixTransform K dep τ u (fun α' => R.Z α' ω) (endpointIndex K dep τ α))
        (fun α ω => chainPrefixTransform K dep τ u (initialShear K dep y fun α' => R.Z α' ω) (endpointIndex K dep τ α))
        (K.π / 4) :=
      hEval _ _ _ hShearApprox fun α v => chainPrefixTransform K dep τ u v (endpointIndex K dep τ α)
    have hTranslatedCopiesEq : (fun α (ω : SampleDomain) => chainPrefixTransform K dep τ u (initialShear K dep y fun α' => R.Z α' ω)
          (endpointIndex K dep τ α)) =
        G.shearCoordinates dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * chainLength2 K τ l))
          (fun α ω => chainPrefixTransform K dep τ u (fun α' => R.Z α' ω) (endpointIndex K dep τ α)) := by
      funext α ω
      rw [shearCoordinates_apply_pointwise]
      simp only [pow_mul, ← hu]
      exact congrFun (transfer_comp_baseShear_embed hs u y fun α' => R.Z α' ω) α
    rw [hTranslatedCopiesEq] at hScaledTranslatedApprox
    have E6 := hEval _ _ _ (hDisagreeSymm _ _ _ hTranslatedApprox) fun α v =>
      G.shearCoordinates dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * chainLength2 K τ l)) v α
    rw [← shearCoordinates_eq_pointwise, ← shearCoordinates_eq_pointwise] at E6
    have T := hDisagreeTrans _ _ _ _ _ (hDisagreeTrans _ _ _ _ _ E2 hScaledTranslatedApprox) E6
    have hDoubleScaledLocal : ∀ α, Loc (renameFamily gShear (renameFamily gTransfer R.endpointFrame) α) :=
        fun α => ((hDataZ _).rename2 gTransfer).rename2 gShear
    have hWeightedDigitsLocal : ∀ α, Loc (G.shearCoordinates dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * chainLength2 K τ l))
        (renameFamily gTransfer R.endpointFrame) α) := by
      intro α
      rw [shearCoordinates_eq_pointwise]
      exact loc_comp_fin_tuple (renameFamily gTransfer R.endpointFrame) hScaledBaseLocal fun v =>
        G.shearCoordinates dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * chainLength2 K τ l)) v α
    have E7 := hDisagreeRename _ _ _ gTransfer⁻¹ hDoubleScaledLocal hWeightedDigitsLocal T
    have hInv : renameFamily gTransfer⁻¹ (renameFamily gTransfer R.endpointFrame) = R.endpointFrame := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : renameFamily (gTransfer⁻¹ * gShear * gTransfer) R.endpointFrame =
        renameFamily gTransfer⁻¹ (renameFamily gShear (renameFamily gTransfer
        R.endpointFrame)) := by
      rw [hComp, hComp]
    rw [renameFamily_shearCoordinates, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end PrimeStepConditions

end ArithBounds.PrimeFrameApproximation
