/- Reading edition
Combines logarithmic cost estimates and bounds on low digit errors to transfer valuation
domination to a restricted family over new moduli.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem three_le_log_of_large_scale {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_31622_le : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem sqrt_log_cost_le_and_bound_le_half {x S₁ deltaR : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ deltaR) :
    20 * √x * (1 + Real.log (√x / deltaR)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (by positivity) hδ
  have hThreeLeLogS : 3 ≤ Real.log S₁ := three_le_log_of_large_scale hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have hTGeOne : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hTPos2 : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have hLogTLe2 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log hTPos2 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / deltaR ≤ S₁ := by
    rw [div_le_iff₀ hDeltaRPos]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / deltaR) ≤ 1 + 1.5 * L := by
    have h1 : t / deltaR ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hTPos2.le
    have h2 : Real.log (t / deltaR) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hTPos2.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg hTPos2.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hLEq : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have hLogUpper : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_31622_le
      linarith
    have hLNonneg : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hLNonneg
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [hLEq]; have := mul_le_mul_of_nonneg_left hLogUpper (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have hExpEqPow2 : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem low_digit_sum_le_o_one_of_le_five {sc : InfiniteDepthScaling} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : PrimePowerApproximation.lowDigitSum sc k ≤ o₁ sc := by
  unfold o₁ PrimePowerApproximation.lowDigitSum
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem exists_restriction_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * deltaR) (ε + o₁ sc),
        s'.y = restrict2 1 q' s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR q' _ hT _ hS hP hParams hz hZSpec hcz hr hR
    hCardBound17 hD hLogQAddLeU hlo _ hQBound33 hqScaledLe hQPrimeLe6 hcard0 s
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : 0 < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hCardGeOne : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hZSpec) hcz
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeQPrime : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQAddLeU α]
  have hQPrimeLeQ : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
    have := hqScaledLe α
    nlinarith [hOneLeQPrime α]
  have hLogQPrimeBound : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [hOneLeQPrime α]) (hQPrimeLeQ α)).trans (hLogQUpper α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (hQPrimeLe6 α) (hLogQPrimeBound α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hMNonneg : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hOneLeQ α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have hOneLeLogT : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le hTPos]
      have := Real.exp_one_lt_d9
      have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have hTenLeT : (10 : ℝ) ≤ sc.T := hTenLeTenPow.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogQAddLeU α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨ceilExpM, hQf⟩ : ∃ ceilExpM : σ → ℕ, ∀ α, ceilExpM α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have hCeilPos : ∀ α, 0 < ceilExpM α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (ceilExpM α) := fun α => ⟨(hCeilPos α).ne'⟩
  have hExpLe6 : ∀ α, Real.exp (M α) ≤ ceilExpM α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have hMLeLog : ∀ α, M α ≤ Real.log (ceilExpM α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast hCeilPos α)]; exact hExpLe6 α
  have hLogLeMSucc : ∀ α, Real.log (ceilExpM α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hCeilPos α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (hMNonneg α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((ceilExpM α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have hExpTenLogT : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hTPos]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ceilExpM α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hOneLeQ α]), hExpTenLogT]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ ceilExpM α := hExpLe6 α
  have hLoLeLog : ∀ α, lo ≤ Real.log (ceilExpM α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (hMLeLog α)
  have hLogScaleQLeUAdd : ∀ α, Real.log (ceilExpM α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogLeMSucc α, hMU α]
  have J : ∀ α, w.VanishingWeights sc (ceilExpM α) ((P α).toBoundedStep h η) := fun α =>
    ((hS (P α) (hP α)).1 (ceilExpM α) (hLoLeLog α) (hLogScaleQLeUAdd α)).some
  have hcell := PrimePowerApproximation.restrict_stack_change_modulus (a := fun α => (P α).toBoundedStep h η) (Q := ceilExpM) hqScaledLe hQ
    (fun α => (hLogScaleQLeUAdd α).trans hQBound33) hT hcard J s.good hζ'
  have hS1Pos : 0 < S₁ := by linarith [hr.hBase3]
  have hOneLeCardMulZ : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := sqrt_log_cost_le_and_bound_le_half hOneLeCardMulZ hCardBound17 hr.hBase3 hr.lo_le2
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have hS0GeOne : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hOneLeCardMulZ
  have hS0Le : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.hBase3])
      _ = S₁ := Real.sqrt_sq hS1Pos.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [hOneLeQ α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.hHundredLe7]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have hTransfer := TransferCertificate.pathApprox_restrictModulus hr 1 (by push_cast; linarith [hr.hBase3]) q' hS0GeOne hS0Le hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', restrict2 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine TransferCertificate.pathApprox_mono hTransfer (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := ControlledApprox.restrict2 1 q' s.controlled_approx_of_same_point X hX
    have a2 := hcell X hX
    have he : PrimePowerApproximation.lowDigitSum sc 2 ≤ o₁ sc := low_digit_sum_le_o_one_of_le_five hOneLeT (by norm_num)
    have hExpEqPow2 := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((restrict2 1 q' s.y).Y X) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X)
        ≤ dist ((restrict2 1 q' s.y).Y X) ((restrict2 1 q' (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) +
          dist ((restrict2 1 q' (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X)
            ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.VanishingWeights sc (Q α) (boundedStepFamily h η P α)) := fun Q _ _ hQBound α =>
      (hS (P α) (hP α)).1 (Q α) (hQBound α).1 (hQBound α).2
    have := PrimePowerApproximation.dominates_restrict hT hcard hQBound33 hqScaledLe hLogQAddLeU s.y hex hab
    exact dominance_mono_upper_error le_rfl (by linarith [low_digit_sum_le_o_one_of_le_five (sc := sc) hOneLeT (k := 2) (by norm_num)]) this

end ZetaTheory.WeightedStepFiberCompatibility
