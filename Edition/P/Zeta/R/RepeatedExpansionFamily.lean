/- Reading edition
Defines index swapping and repeated families, proves auxiliary arithmetic and square-root
identities, and combines them to bound distances and transfer monotonicity for N-fold
repeated expansions.
-/

module

public import P.Zeta.Z.ZetaStackComparisons
public import P.Zeta.S.SumTypeAndProductReindexing
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.R.RepeatedSumConcentration
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.StackAsympMonotonicity
public import P.Zeta.S.StackedWeightEvaluation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.RepeatedExpansion

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : ZeroEstimates.Setup2}

def swapIndexEquiv (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def repeatFamily (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : StructuralData w (Box q)) :
    StructuralData w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  TransferCertificate.comap2 (swapIndexEquiv N q) (TransferCertificate.uniform_fibers_equiv (swapIndexEquiv N q)) (replicateFamily N y)

theorem sqrt_sum_const_sq (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem ten_pow_nine_mul_le_pow_seven {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have h6 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem sqrt_product_le_pow {n M Θ ε o L : ℝ} (hnNonneg : 0 ≤ n) (hSizeNonneg3 : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (hkAux4 : ε ≤ 1) (hONonneg : 0 ≤ o) (hOBound4 : o ≤ 1) (hLNonneg5 : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have hSqrtLe : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have hSqrtNonneg2 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hSqrtThetaMulSelf : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have hTenLe2 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) hSqrtLe hSqrtNonneg2 (by linarith)
  have hSqrtBound : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right hTenLe2 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, hSqrtThetaMulSelf, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL hLNonneg5 (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem mul_le_scaled_sq {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (hhPos2 : 0 ≤ h) (hTPos4 : 0 ≤ T) (hNLeT : N ≤ T) (hDLeHTheta : D ≤ h * Θ)
    (hTenPowNineLe : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hNLeT hDLeHTheta hD0 hTPos4) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left hTenPowNineLe (mul_nonneg hTPos4 hhPos2)
    _ = h * T ^ 2 := by ring

theorem weighted_growth_bound {h T Θ : ℝ} (hOneLeT5 : 1 ≤ T) (hh : T ^ 10 ≤ h) (hOneLeHT4 : Real.log (h * T) ≤ Θ)
    (hLogTLeTheta3 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have hTPos4 : 0 < T := by linarith
  have hhPos2 : 0 < h := lt_of_lt_of_le (pow_pos hTPos4 _) hh
  have hLogLe : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) hTPos4.ne']
    linarith
  have h6 : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left hLogLe (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := h6.trans hh

theorem repeat_dist_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → WeightSystem}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : HasLocalProductExpansion w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (hEtaNonneg7 : 0 ≤ η) (J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η P α))
    (hWidthPos3 : ControlledApprox (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (s.ζ α).toStructuralData)
      (η * Real.sqrt (Fintype.card τ)))
    (X : SampleDomain → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : Uniform2 X) :
    dist ((repeatFamily N s.y).Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : SampleDomain → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : Uniform2 V :=
    nondegenerate_comp_balanced (embed_copy_balanced N (q := q)) _
      (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (swapIndexEquiv N q)) X hX)
  have h1 : dist ((StructuralData.stack fun _ : Fin N => s.y).Y V)
      ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    ControlledApprox.stack (fun _ : Fin N => s.controlled_approx_of_same_point) V hV
  have h2 : dist ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V)
      ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    ControlledApprox.stack (fun _ : Fin N => hWidthPos3) V hV
  have h3 := StackedWeights.stack_stack_eval_eq_pairing N J X hX
  rw [sqrt_sum_const_sq N _ hε0] at h1
  rw [sqrt_sum_const_sq N _ hEtaNonneg7] at h2
  change dist ((StructuralData.stack fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((StructuralData.stack fun _ : Fin N => s.y).Y V)
    ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V)
    ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V)
  rw [dist_comm ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem repeat_expansion_bounds (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → WeightSystem} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      HasUniformPathApproximation (repeatFamily N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η P α)) (X : SampleDomain → ∀ k : τ × Fin N, ZMod (q k.1)), Uniform2 X →
        dist ((repeatFamily N s.y).Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, AsympMonotone s.y S Λ em → AsympMonotone (repeatFamily N s.y) S (N * Λ) (N * em) := by
  obtain ⟨ceOne, C₁, hSquareOne, -, Hn⟩ := unselected_le_sqrt hH
  obtain ⟨ceTwo, C₂, squareSite, -, hExtend2⟩ := lift_stack_near_zeta hH
  obtain ⟨ceThree, hThree⟩ := admissibleDefect_scale_consequences 10
  refine ⟨max ceOne (max ceTwo ceThree), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hC1⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hC2Spec⟩ := hExtend2 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hC3⟩ := hThree ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x bound12 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP hLogTwoLe hRBound hRNonneg hD0 hDLeHTheta hONonneg hEpsBound hε0 hkAux4 hThetaN hNLeT s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have hC2Le : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hSevenLe : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have hC1Le : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have hC2Le2 : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have hTenLe : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := admissibleDefect.mono hx hc1 hC1Le le_rfl hS
  have hFirst := admissibleDefect.mono hx hC2Le hC2Le2 le_rfl hS
  have hFinite := admissibleDefect.mono hx hc3 hTenLe le_rfl hS
  obtain ⟨-, -, -, hHiBound, hLoLeY, env, hr, -, -, hTLeH⟩ := hC3 hx hFinite
  have hHundredLe : (100 : ℝ) ≤ Θ := hS.step.ge
  have hThetaOne : (1 : ℝ) ≤ Θ := by linarith
  have hScaleLeTheta : bound12 ≤ Θ := hS.hScaleBoundLeTheta
  have hThetaBound : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have hPowLeT : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ hThetaOne hSevenLe).trans hS.step.pow_le
  have hThetaLePow2 : Θ ≤ Θ ^ 7 := le_self_pow₀ hThetaOne (by norm_num)
  have hTenPowNineLe : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (ten_pow_nine_mul_le_pow_seven hHundredLe).trans hPowLeT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeLog : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLogLeTheta : Real.log sc.T ≤ Θ := env.log_square_le_of_size.trans hScaleLeTheta
  have hTY : sc.T ≤ sc.Y := by
    have hTLeHT : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans hTLeH
      nlinarith
    linarith
  have hOneLeLogY : 1 ≤ Real.log sc.Y := hOneLeLog.trans (Real.log_le_log hTPos4 hTY)
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left hOneLeLogY (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.secondUpperBound]
  have hhPos2 : 0 < h := lt_of_lt_of_le (pow_pos hTPos4 _) hTLeH
  have hOLeOne : o ≤ 1 := hEpsBound.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num))
  have hRpowLe2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hNLeT2 : (N : ℝ) ≤ sc.T := hNLeT.trans hRpowLe2
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => repeat_dist_le N s hε0 hS.etaPos.le J (hC2Spec hx hFirst hmn hP hLogTwoLe J s.ζ) X hX, ?_⟩
  ·
    have hMain := hC1 (q := q) hx hSn hmn hP hLogTwoLe hONonneg hEpsBound hε0 s
    have hOneLe : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have hNDBound : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := mul_le_scaled_sq hD0 hhPos2.le hTPos4.le hNLeT2 hDLeHTheta hTenPowNineLe
    have hRSqLe : R ^ 2 ≤ N := (pow_le_pow_left₀ hRBound hRNonneg 2).trans hThetaN
    have hRT : R ≤ sc.T := by linarith
    have hStep := approx_inputs_of_repeated_sum hr hRT hNLeT2 hNDBound s.rat hMain hRSqLe hOneLe
    have hTrans := pathApprox_comap (TransferCertificate.uniform_fibers_equiv (swapIndexEquiv N q))
      (pathApprox_comap (embed_copy_balanced N (q := q)) hStep)
    refine pathApprox_mono hTrans ?_ ?_ le_rfl
    · have hBound := sqrt_product_le_pow (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) hHundredLe hNLeTheta hThetaBound hε0 hkAux4
        hONonneg hOLeOne (by linarith) hLogLeTheta
      have hSqrtNonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left hBound hSqrtNonneg
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := weighted_growth_bound hOneLeT5 hTLeH (hS.hT.trans hScaleLeTheta) hLogLeTheta (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact asympMonotone_comap _ (asympMonotone_comap _ (ZetaTheory.SieveParams.WideScaleTransfer.asymp_monotone_stack (N := N) (F := fun _ => s.y) fun _ => hm))

end ZetaTheory.SieveParams.Sieve.RepeatedExpansion

end
