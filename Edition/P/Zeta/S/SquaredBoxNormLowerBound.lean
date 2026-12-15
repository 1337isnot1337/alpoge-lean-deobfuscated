/- Reading edition
Develops scaling and nonnegativity facts for chosen norms and cross energies, then
upgrades a linear box norm lower bound to a squared one with sixth-scale error.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.G.GramLowerBoundForApproximateAddition
public import P.Zeta.G.GramBoxEstimates
public import P.ZeroEstimates.S.ShiftedPairIndependenceTools
public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

private theorem choice_norm_smul2 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : StructuralData w Γ) :
    familyNorm (StructuralData.smul c y) = c * familyNorm y := by
  unfold familyNorm
  split_ifs with h
  · exact normOf_smul _ _
  · simp

private theorem choice_norm_nonneg {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) : 0 ≤ familyNorm y := by
  unfold familyNorm
  split_ifs
  · exact normOf_nonneg _
  · exact le_refl _

private theorem choice_norm_stack_sq_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, CellStableFamily w sc q (a x)) (hζ : ∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) :
    familyNorm (StructuralData.stack fun x => (ζ x).toStructuralData) ^ 2 ≤
      ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hSumAddCardDivNonneg : 0 ≤ ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => crossEnergy_nonneg _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold familyNorm
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toStructuralData.Y fun o => h.choose o x).mean2 = 0 ∧
        Invariant2 (fun o => h.choose o x) ((ζ x).toStructuralData.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toStructuralData.mean _ (hU x), (ζ x).toStructuralData.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hx hx
    have hper : ∀ x, norm2 ((ζ x).toStructuralData.Y fun o => h.choose o x) ^ 2 ≤ crossEnergy sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).norm_sq_eq_weighted_step_sum _ (hU x)
        linarith [(abs_le.mp this).2]
    show norm2 (coneSum Finset.univ fun x => (ζ x).toStructuralData.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm2 ((ζ x).toStructuralData.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (crossEnergy sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using hSumAddCardDivNonneg

theorem profile_cell_stack_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ smallModulus : ℕ} [NeZero q₁] [NeZero smallModulus]
    (ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) (hζ : ∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x))
    (v : Fin 3) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus) (hDataZ : Uniform2 Z) :
    norm2 ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ^ 2 ≤
      ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) +
        (Fintype.card (GridParameters Φ β r) : ℝ) / sc.T := by
  rw [← unselectedFactor_eq_normFromZero _ Z hDataZ]
  set P := StructuralData.stack fun x => (ζ x).toStructuralData with hP
  have hle : familyNorm (coordinateSetoid (β := β) (some (threePoints v)) smallModulus P) ≤ familyNorm P := by
    unfold coordinateSetoid
    rw [choice_norm_smul2]
    have h1 := GradedFlag.unselectedFactor_pushed_le (q' := fun _ : GridParameters Φ β r => smallModulus) (some (threePoints v)) (2 * r : ℝ≥0)
      (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) P)
    rw [choice_norm_smul2] at h1
    by_cases hρ : (shiftedLevelCount β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact choice_norm_nonneg _
    · calc ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * familyNorm _ ≤ ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * ((shiftedLevelCount β r : ℝ≥0) * familyNorm P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = familyNorm P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := choice_norm_nonneg (coordinateSetoid (β := β) (some (threePoints v)) smallModulus P)
  calc familyNorm (coordinateSetoid (some (threePoints v)) smallModulus P) ^ 2 ≤ familyNorm P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := choice_norm_stack_sq_le ζ hζ

def boxNormLowerStatement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) - C * PrimePowerApproximation.lowDigitSum sc 5 ≤ norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))

theorem crossEnergy_nonneg3 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ crossEnergy n a b := by
  unfold crossEnergy
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem sq_sub_two_mul_le_sq_of_sub_le {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with hOrder | hOrder
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem le_rpow_of_pow_le_of_large_exponent {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have hThetaPowLeT : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hThetaNonneg14 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg14]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) hThetaPowLeT (by norm_num)

theorem theta_mul_scale_five_le_scale_six_sq {Θ : ℝ} {sc : InfiniteDepthScaling} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have h1 := le_rpow_of_pow_le_of_large_exponent hT hc hΘ
  unfold PrimePowerApproximation.lowDigitSum
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  rw [e, Real.rpow_add hTPos]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTPos.le _)

def boxNormSqLowerStatement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) - C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) ≤ norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) ^ 2

theorem profile_family_energy_bound {c : ℕ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 : ℕ} [NeZero modulus7]
    (hR : ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0)
    (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) :
    (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) ≤ Θ * (Fintype.card (GridParameters Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := ZeroEstimates.SamplePolynomial.exists_nondegenerate_loc_pair modulus7 modulus7
  have hX : Uniform2 X := AuxiliaryTheory.PrimeCoordinates.Uniform2.toPaired hXY
  calc (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) ≤ ∑ _x : GridParameters Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ZetaTheory.PrimePowerApproximation.GramBoxEstimates.crossEnergy_self_le (J x) hX).trans hR.env.secondUpperBound
    _ = Θ * (Fintype.card (GridParameters Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem box_norm_sq_lower_of_lower (h₁ : boxNormLowerStatement) : boxNormSqLowerStatement := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQLeAux hq₁ hQ hY hl₁ hl₂ hmThree hRange hmBound hmSpan
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hQ₁ : sc.T ^ C₁ * (smallModulus : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeT (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ hQLeAux hq₁ hQ₁ hY hl₁ hl₂ hmThree hRange hmBound hmSpan J v B' Z hU
  have hB := profile_family_energy_bound hR J
  set N : ℝ := (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) with hNEq3
  set x : ℝ := norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) with hxDef
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hM
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hThetaNonneg14 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.hSizeLeTheta
  have hLowDigitFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith) _
  have hLowDigitSixSqNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := sq_nonneg _
  have hThetaMulFiveLeSixSq : Θ * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 :=
    theta_mul_scale_five_le_scale_six_sq (le_max_right _ _) hR.env.powerBound2
  have hLowDigitFiveLeSixSq : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
    have := theta_mul_scale_five_le_scale_six_sq (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact hOneLeT)
    simpa using this
  have hNNonneg : 0 ≤ N := by
    rw [hNEq3]; exact Finset.sum_nonneg fun _ _ => crossEnergy_nonneg3 _ _ _
  have hs := sq_sub_two_mul_le_sq_of_sub_le (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) hLowDigitFiveNonneg)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt hNNonneg] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (GridParameters Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have hSqrtTermLe : 2 * Real.sqrt N * (|C₁| * PrimePowerApproximation.lowDigitSum sc 5) ≤ K * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * PrimePowerApproximation.lowDigitSum sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * PrimePowerApproximation.lowDigitSum sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) hLowDigitFiveNonneg)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * PrimePowerApproximation.lowDigitSum sc 5) =
        2 * |C₁| * M * (PrimePowerApproximation.lowDigitSum sc 5 + Θ * PrimePowerApproximation.lowDigitSum sc 5) := by ring
    have h5 : 2 * |C₁| * M * (PrimePowerApproximation.lowDigitSum sc 5 + Θ * PrimePowerApproximation.lowDigitSum sc 5) ≤ 2 * |C₁| * M * (2 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hKMulEq : 2 * |C₁| * M * (2 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2) = K * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M ≤ max C₁ K * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hLowDigitSixSqNonneg) hMNonneg
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower
