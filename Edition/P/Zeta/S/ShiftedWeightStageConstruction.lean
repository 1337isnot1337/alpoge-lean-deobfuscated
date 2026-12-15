/- Reading edition
Shows that reindexing preserves local product expansions and valuation dominance, then
constructs a stage expansion from shifted weights under quantitative hypotheses.
-/

module
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RepeatedStackValuationTransfer
public import P.Zeta.R.RestrictionValuationTransfer
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.StackReindexing
public import P.Zeta.S.StackCurryingAndReplication

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem graded_family_cast_index_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} {P : σ → WeightSystem} {modulus13 : ℕ} [NeZero modulus13]
    {t t' : σ} (ht : t = t') (j : w.VanishingWeights sc modulus13 ((P t).toBoundedStep h η)) :
    (cast (congrArg (fun u => w.VanishingWeights sc modulus13 ((P u).toBoundedStep h η)) ht) j).toRationalApproximantFamily.toStructuralData = j.toRationalApproximantFamily.toStructuralData := by
  subst ht
  rfl

theorem reindex_expansion_with_dominance {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : HasLocalProductExpansion w sc h η P q D R o ε) :
    ∃ s' : HasLocalProductExpansion w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hReindexedVal : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), TransferCertificate.comap2 g (TransferCertificate.uniform_fibers_equiv g) s.y,
    TransferCertificate.pathApprox_comap (TransferCertificate.uniform_fibers_equiv g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have hNondegReindexed : Uniform2 fun o => g (X o) := TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv g) X hX
    have h1 := s.controlled_approx_of_same_point _ hNondegReindexed
    have h2 := stack_eval_reindex d (fun α => (s.ζ α).toStructuralData) _ hNondegReindexed
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((StructuralData.stack fun a => (s.ζ (d a)).toStructuralData).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' hQPrime7 J'
    let J : ∀ α, w.VanishingWeights sc (Q' (d.symm α)) ((P α).toBoundedStep h η) := fun α =>
      cast (congrArg (fun t => w.VanishingWeights sc (Q' (d.symm α)) ((P t).toBoundedStep h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have hFiberReindex : ∀ α, (J α).toRationalApproximantFamily.toStructuralData = (J' (d.symm α)).toRationalApproximantFamily.toStructuralData := fun α =>
      graded_family_cast_index_eq (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => hQPrime7 (d.symm α)) J
    have h1 := le_comap_right hA' (TransferCertificate.uniform_fibers_equiv g)
    let reindexEquiv : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := le_comap_equiv_left h1 reindexEquiv
    have hStackTransfer : ControlledApprox (TransferCertificate.comap2 reindexEquiv (TransferCertificate.uniform_fibers_equiv reindexEquiv) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))
        (StructuralData.stack fun a => (J' a).toRationalApproximantFamily.toStructuralData) 0 := by
      intro A hA2
      have h4 := stack_eval_reindex d.symm (fun a => (J' a).toRationalApproximantFamily.toStructuralData) A hA2
      have hpi : (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) = StructuralData.stack fun α => (J' (d.symm α)).toRationalApproximantFamily.toStructuralData := by
        congr 1
        funext α
        exact hFiberReindex α
      show dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => reindexEquiv (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := le_of_close_left h2 hStackTransfer
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (liftAdd (reindexEquiv A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      reindexEquiv A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [hReindexedVal]
    rfl

theorem shifted_weight_exponent_sum_nonneg (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold WeightSystem.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨hKLower, hKUpper⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : topScaleIndex η ≤ 0 := by
      unfold topScaleIndex
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem exists_stage_of_shifted_expansion : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ deltaR ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (shiftedWeightSystem m f α).withinBounds m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    TransferCertificate.ApproxRegime S S₁ deltaR → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * deltaR ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : HasLocalProductExpansion w sc h η (shiftedWeightSystem m f) (fun _ => qs) D R o ε, familyNorm s.y ≤ ν →
      ∃ S' : StageExpansion w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := exists_repeated_stack_transfer
  obtain ⟨c₂, hc₂⟩ := exists_restriction_transfer
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ deltaR ν e N E ρ o' ε' hScaleOk he hSup hAuxCondition hh hFinalCondition
    hqz hCond6 hUBound11 hZEq12 hqBound2 hScales hN1 hCLogTNonneg hHeightLe32 hNCondition hRS hRatioCondition hR1 hDataEq hLower3 hLogQAddLeU hLogSumLeU hUT hDE hρ ho' hε' s hsNeNu
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hScaleOk.1
  have hTPos : 0 < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  have hOneLeSOne : (1 : ℝ) ≤ S₁ := by linarith [hScales.hBase3]
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hScales.hHundredLe7])
  have hS0 : 0 ≤ S := by linarith [hScales.hHundredLe7]
  have hFifthMulLogNonneg : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hProdCardNonneg : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have hELeInvPowLeft : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have hELeInvPowRight : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have hCardMulZNonneg : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg hProdCardNonneg (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hOneLeN) hCardMulZNonneg]
  have hNDLeScaledS : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right hOneLeN hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have hLeftLeMax : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hRightLeMax : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have hLoCOneLeU : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) hLogTNonneg
    linarith
  have hLoAddLogLeU : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) hLogTNonneg
    linarith
  have hLogQsAddLogLeU : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, hStepOne2, -⟩ := hc₁ (P := shiftedWeightSystem m f) (q := fun _ => qs) N hScaleOk hELeInvPowLeft hSup hAuxCondition (fun _ => hFinalCondition)
    (fun _ => hqz) hCond6 (hcz.trans hCLogTNonneg) hScales hRS (hcz.trans hHeightLe32) hD (fun _ => hLogQsAddLogLeU) hLoCOneLeU hUBound11 hUT hN1 hNCondition hNDLeScaledS
    hRatioCondition hLower3 Fintype.card_pos s hsNeNu
  have hCardProdEq : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hModulusMulTLe : ∀ p : Fin N × (Λ × Fin (m + 1)), (dyadicModulus m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [dyadicModulus]
      push_cast
      exact hqBound2 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hLogModulusLower : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (dyadicModulus m e p.2) := fun p => by
    simp only [dyadicModulus]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact hZEq12 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, hSecondBound⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => dyadicModulus m e p.2) hScaleOk hELeInvPowRight hSup
    (fun p => hAuxCondition p.2) (fun _ => hFinalCondition) (fun _ => hqz) hCond6 (by rw [hCardProdEq]; exact hCLogTNonneg) hScales hR1
    (by rw [hCardProdEq]; exact hHeightLe32) hDataEq (fun _ => hLogQsAddLogLeU) hLoAddLogLeU hUBound11 hUT hModulusMulTLe hLogModulusLower hpos s1
  obtain ⟨reassociated, hReindexed⟩ := reindex_expansion_with_dominance (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have hCardAssocProdEq : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hFifthLogLeSixthLog : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeSOne (by norm_num)) hLogSNonneg
  have hsum := shifted_weight_exponent_sum_nonneg η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨frame, hFrameBound⟩ := HasLocalProductExpansion.mono (D' := stageDegreeBound2 h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold stageDegreeBound2
      rw [hCardAssocProdEq]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [hCardAssocProdEq, hCardProdEq]
      exact hρ)
    ho' (by linarith) (show HasLocalProductExpansion w sc h η (shiftedWeightSystem m fun α : Fin N × Λ => f α.2) (dyadicModulus m e) _ _ _ _ from reassociated)
  refine ⟨frame, fun δ hA => ?_⟩
  have h1 : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η fun p : Fin N × (Λ × Fin (m + 1)) => shiftedWeightSystem m f p.2) s1.y lo U δ := by
    rw [hStepOne2]
    exact dominatesValuation_replicate hN1 hA
  have h3 := hReindexed lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (hSecondBound δ h1)
  have h4 : PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m fun α : Fin N × Λ => f α.2) reassociated.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [hFrameBound]
  exact dominance_mono_upper_error (by linarith) (by linarith) h4

end ZetaTheory.SieveParams.towerOutputBound
