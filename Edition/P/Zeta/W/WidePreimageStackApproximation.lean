/- Reading edition
Formulates and proves the stacked approximation bound for the wide preimage of a power
region using weight scaling lemmas, empty-index handling, shift bijectivity, and
single-coordinate approximant comparisons.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.P.PeakWindowOffsetEstimates
public import P.Zeta.W.WidePreimageAsympMonotonicity
public import P.Zeta.M.ModularShiftAssociativityCount
public import P.Zeta.S.ShiftComparisonOfApproximants
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.W.WeightTruncationAndModulusGrowth
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.W.WeightedRationalApproximantSums
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def WidePreimageStackBound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z radius3 US zc : ℝ},
    ParameterSet h η β r k₀ →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S →
    ∀ gradedFamily3 : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁' ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (gradedFamily3 x)) →
      Le liftAdd (stackScaledComap (β := β) s.y) (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData)
        ((2 * δ₁ + C * PrimePowerApproximation.lowDigitSum sc 8 + C * (segmentDegree β r + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (GridParameters Φ β r)))

variable {w : ZeroEstimates.Setup2}

private theorem scale_weight_le_one {β : ℝ} {r : ℕ} (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction shiftedLevelCount
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem le_stack_scaled_comap {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le liftAdd ξ y δ) :
    Le liftAdd (stackScaledComap (β := β) ξ) (stackScaledComap (β := β) y) (δ * Real.sqrt (segmentDegree β r + 1)) := by
  have hl : ∀ l : Fin (segmentDegree β r + 1), Le liftAdd (ξ.smul (levelFraction β r l)) (y.smul (levelFraction β r l)) δ := by
    intro l
    refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul h _) ?_
    have h1 : ((levelFraction β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast scale_weight_le_one l
    have h0 : (0 : ℝ) ≤ levelFraction β r l := (levelFraction β r l).2
    nlinarith
  have hc := TransferCertificate.le_comap_equiv_left (TransferCertificate.le_comap_right (TransferCertificate.le_stack hl)
    (TransferCertificate.uniform_fibers_equiv (wideBoxEquiv (Φ := Φ) (β := β) (r := r) q))) (wideBoxEquiv (Φ := Φ) (β := β) (r := r) Q)
  refine TransferCertificate.le_mono_error2 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem controlled_approx_wide_preimage {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → StructuralData w (ZMod Q)) :
    ControlledApprox (stackScaledComap (β := β) (StructuralData.stack F)) (StructuralData.stack fun x : GridParameters Φ β r => (F x.1).smul (levelFraction β r x.2)) 0 := by
  classical
  intro X hX
  have hEachXNondeg : ∀ x : GridParameters Φ β r, Uniform2 fun o => X o x := fun x =>
    nondegenerate_component3 (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : mutuallyIndep fun (x : GridParameters Φ β r) (o : SampleDomain) => X o x := (nondegenerate_family_iff.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hind
    (x := fun x : GridParameters Φ β r => levelFraction β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨polar_of_firstMoment_eq_zero (((F x.1).smul (levelFraction β r x.2)).mean _ (hEachXNondeg x)),
        ((F x.1).smul (levelFraction β r x.2)).fix _ (hEachXNondeg x)⟩
  have heq : (stackScaledComap (β := β) (StructuralData.stack F)).Y X =
      (StructuralData.stack fun x : GridParameters Φ β r => (F x.1).smul (levelFraction β r x.2)).Y X := by
    show coneSum Finset.univ (fun l => levelFraction β r l • coneSum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      coneSum Finset.univ fun x : GridParameters Φ β r => levelFraction β r x.2 • (F x.1).Y fun o => X o x
    rw [boxSum_prod hK _ hmem]
    simp only [smul_boxSum]
  rw [heq, dist_self]

private theorem controlled_approx_symm2 {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem to_bounded_step_const_mul (P : WeightSystem) (c : ℝ≥0) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => c * P j k) h η = c • P.toBoundedStep h η := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem within_bounds_const_mul {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    WeightSystem.withinBounds (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexCondition => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => hIndexCondition (by simp [h0])

private theorem le_smul_approximant_of_comparison {c₀ : ℕ}
    (hcc : ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.VanishingWeights sc Q a)
      (_J' : w.VanishingWeights sc Q b) {Q₂ : ℕ} [NeZero Q₂] (hZetaAux : w.VanishingWeights sc Q₂ a) {ζ : CellStableFamily w sc q a}
      {ζ' : CellStableFamily w sc q' b}, PrimePowerApproximation.CellApproximationBounds ζ → PrimePowerApproximation.CellApproximationBounds ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → PrimePowerApproximation.isAdmissible2 sc →
      Le (PrimePowerApproximation.addLiftedResidue q q') ζ.toStructuralData ζ'.toStructuralData (PrimePowerApproximation.lowDigitSum sc 2))
    {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : WeightedStepFiberCompatibility.HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zc) {P upperStep2 : WeightSystem} (hP : P.withinBounds m k₀ k₁) (hPb : upperStep2.withinBounds m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ upperStep2 j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (hZcLeLogQ : zc ≤ Real.log q) (hLogQUpper4 : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (hScaledQLe : Q ≤ Q₂)
    (hLogQTwoUpper2 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (hqMulTPowLeQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (baseFamily : CellStableFamily w sc q (P.toBoundedStep h η)) (hZetaAux7 : PrimePowerApproximation.CellApproximationBounds baseFamily)
    (auxFamily : CellStableFamily w sc q' (upperStep2.toBoundedStep h η)) (hAuxApprox2 : PrimePowerApproximation.CellApproximationBounds auxFamily) :
    Le (PrimePowerApproximation.addLiftedResidue q q') (baseFamily.toStructuralData.smul c) auxFamily.toStructuralData (5 * PrimePowerApproximation.lowDigitSum sc 2) := by
  have hPc : WeightSystem.withinBounds (fun j k => c * P j k) m k₀ k₁ := within_bounds_const_mul hP hc
  have hAverageProfile : WeightSystem.withinBounds (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := GradedFamilyTransfer.within_bounds_average hP hPc
  have hBoundedStepSmul : WeightSystem.toBoundedStep (fun j k => c * P j k) h η = c • P.toBoundedStep h η := to_bounded_step_const_mul P c h η
  have hBoundedStepAverage : WeightSystem.toBoundedStep (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + c • P.toBoundedStep h η) := by
    rw [GradedFamilyTransfer.to_bounded_step_average P (fun j k => c * P j k), hBoundedStepSmul]
  have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast hScaledQLe
  have hLogQLeU : Real.log Q ≤ U := (Real.log_le_log hQCastPos hQQ').trans hLogQTwoUpper2
  have hLoLeLogQTwo : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log hQCastPos hQQ')
  obtain ⟨hPAtQ⟩ := (hS P hP).1 Q hlo hLogQLeU
  obtain ⟨hPbAtQ⟩ := (hS upperStep2 hPb).1 Q hlo hLogQLeU
  have hQNonempty := (hS _ hPc).1 Q hlo hLogQLeU
  rw [hBoundedStepSmul] at hQNonempty
  obtain ⟨qWitness⟩ := hQNonempty
  have hPcAtQTwo := (hS _ hPc).1 Q₂ hLoLeLogQTwo hLogQTwoUpper2
  rw [hBoundedStepSmul] at hPcAtQTwo
  obtain ⟨J₂⟩ := hPcAtQTwo
  have hPmAtQ := (hS _ hAverageProfile).1 Q hlo hLogQLeU
  rw [hBoundedStepAverage] at hPmAtQ
  obtain ⟨hSpecWitness⟩ := hPmAtQ
  have hqEstimate := (hS _ hPc).2 q hZcLeLogQ hLogQUpper4
  rw [hBoundedStepSmul] at hqEstimate
  obtain ⟨approxCoeffs, hca⟩ := hqEstimate
  have hPmAtSmallQ := (hS _ hAverageProfile).2 q hZcLeLogQ hLogQUpper4
  rw [hBoundedStepAverage] at hPmAtSmallQ
  obtain ⟨hLower7, hm⟩ := hPmAtSmallQ
  have hLogQLeTPow : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQLeU.trans hUT
  have hLogQTwoLeTPow : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQTwoUpper2.trans hUT
  have hn := PrimePowerApproximation.smul_regular_approx c hqMulTPowLeQ hLogQLeTPow hT hPAtQ qWitness hSpecWitness hm hZetaAux7 hca
  have hab : ∀ j μ, (c • P.toBoundedStep h η) j μ ≤ upperStep2.toBoundedStep h η j μ := by
    intro j μ
    simp only [WeightSystem.toBoundedStep, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab qWitness hPbAtQ J₂ hca hAuxApprox2 hq' hqMulTPowLeQ hQ₂ hLogQTwoLeTPow hLogQLeTPow hT
  refine TransferCertificate.le_mono_error2 (TransferCertificate.le_of_close_left hl (controlled_approx_symm2 hn)) ?_
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem bound_mono_tau {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    ZeroEstimates.hKBound6 τ S ≤ ZeroEstimates.hKBound6 τ' S := by
  unfold ZeroEstimates.hKBound6
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem le_of_not_nonempty_wide_scale {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (GridParameters Φ β r)) (ξ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q))
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le liftAdd ξ y δ := by
  have hBoxPair : ∀ (a : WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q) (d : WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q'),
      liftAdd a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => liftAdd a d) = id := funext fun a => hBoxPair a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => liftAdd (A o) (X o)) = A := funext fun o => hBoxPair _ _
    rw [hf, dist_self]
    exact hδ

private theorem coord_add_shift_bijective {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => liftAdd a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => liftAdd a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem exists_two_moduli_with_log_bounds2 {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, hNOneLower, hNOneUpper⟩ := GradedFamilyTransfer.exists_nat_exp_le_log_le hx₁
  obtain ⟨N₂, hN₂, hNTwoLower, hNTwoUpper⟩ := GradedFamilyTransfer.exists_nat_exp_le_log_le (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have hExpTenLogT : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hTPowTenLeNOne : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← hExpTenLogT]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans hNOneLower
  have hTPowTenLeNTwo : T ^ 10 ≤ (N₂ : ℝ) := by rw [← hExpTenLogT]; exact hNTwoLower
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) hNOneLower
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left hTPowTenLeNOne (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left hTPowTenLeNTwo (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem wide_preimage_stack_bound : WidePreimageStackBound := by
  obtain ⟨c₀, hcc⟩ := PrimePowerApproximation.ShiftComparison3.exists_exponent_le_approximants
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e Θ z radius3 US zc hN s hR hqz hWeightBound hZcLeLogQOnePrime
    hS gradedFamily3 hFamilySpec11
  have hT := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hLowDigitSumLe : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have hKBoundNonneg : 0 ≤ ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S := by unfold ZeroEstimates.hKBound6; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * PrimePowerApproximation.lowDigitSum sc 8 +
      10 * (segmentDegree β r + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.deltaNonneg; have := hR.eNonneg2; have := hR.lambdaNonneg
    have : 0 ≤ PrimePowerApproximation.lowDigitSum sc 8 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
    positivity
  by_cases hNe : Nonempty (GridParameters Φ β r)
  swap
  · exact le_of_not_nonempty_wide_scale (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (stackScaledComap (β := β) s.y)
      (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.one_le_sqrt.2 hM1
  have hQOneCastPos : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have hQOnePrimeCastPos : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ hOneLeT
  have hQOnePrimeLeQOne : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right hQOnePrimeCastPos.le hOneLeTPow) hWeightBound
  have hQOneLeQ : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right hQOneCastPos.le (one_le_pow₀ hOneLeT)) s.qBound2
  have hZcLeLogQOne : zc ≤ Real.log q₁ := hZcLeLogQOnePrime.trans (Real.log_le_log hQOnePrimeCastPos hQOnePrimeLeQOne)
  have hLogQOneLeZ : Real.log q₁ ≤ z := (Real.log_le_log hQOneCastPos hQOneLeQ).trans hqz
  have hTRpowNonneg : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hRadiusCondition := hR.hULower8; have hRAux8 := hR.hUAddLogLeUS
  have hLogQOneLeUS : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) hQOnePrimeCastPos.le) hWeightBound
  obtain ⟨Q, Q₂, hQSpec, hQTwoSpec, hScaledQLe, hqMulTPowLeQ, hQ₂, hlo, hLogQTwoUpper⟩ := exists_two_moduli_with_log_bounds2 (lo := radius3) hOneLeT q₁
  have hLogQTwoUpper2 : Real.log Q₂ ≤ US := by
    have := max_le hTRpowNonneg hR.hRadiusLe4
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : CellStableFamily w sc q₁ ((DefectVanishesOn.extendedProfile3 r η k₀ α.2).toBoundedStep h η),
      PrimePowerApproximation.CellApproximationBounds ζ := fun α => (hR.exists_good_modulus _ (RampProfileBounds.withinBounds_roundingExcess hN α.2)).2 q₁ hZcLeLogQOne hLogQOneLeUS
  choose cellChoice2 hCellChoice using hcell
  have h₁ := le_stack_scaled_comap (β := β) (mul_nonneg hR.deltaNonneg (Real.sqrt_nonneg _)) (s.upper cellChoice2 hCellChoice)
  have hx : ∀ x : GridParameters Φ β r, Le (PrimePowerApproximation.addLiftedResidue q₁ q₁') ((cellChoice2 x.1).toStructuralData.smul (levelFraction β r x.2))
      (gradedFamily3 x).toStructuralData (5 * PrimePowerApproximation.lowDigitSum sc 2) := fun x =>
    le_smul_approximant_of_comparison hcc hT hR.exists_good_modulus (RampProfileBounds.withinBounds_roundingExcess hN x.1.2) (withinBounds_averagedWeight hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (scale_weight_le_one x.2) (fun j k => levelFraction_mul_le_averaged hN x.1.2 x.2 j k) hZcLeLogQOne hLogQOneLeUS hlo hScaledQLe hLogQTwoUpper2 hR.hUSLe
      hq₀ hqMulTPowLeQ hQ₂ (cellChoice2 x.1) (hCellChoice x.1) (gradedFamily3 x) (hFamilySpec11 x)
  have h₂ := TransferCertificate.le_of_close_left (TransferCertificate.le_stack hx)
    (controlled_approx_symm2 (controlled_approx_wide_preimage (β := β) fun α => (cellChoice2 α).toStructuralData))
  have hModEstimate := asymp_monotone_wide_preimage (β := β) hR.lambdaNonneg hR.eNonneg2 s.mod
  have hτ := card_coord_shift_nonassoc_le (σ := GridParameters Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have hRatioSumNonneg : (0 : ℝ) ≤ ∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (GridParameters Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRatioLeInvTPow : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ hQOneCastPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hWeightBound
  have hCardParamsLeT : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hTMulCubeLePow : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hOneLeT (by omega)
  have hTMulInvPowLeInvCube : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hTMulCubeLePow
  have hNegThreePowEqInvCube : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg hTPos.le]
    norm_cast
  have hRatioSumLeNegPow : ∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, hNegThreePowEqInvCube]
    refine le_trans ?_ hTMulInvPowLeInvCube
    exact mul_le_mul hCardParamsLeT hRatioLeInvTPow (by positivity) hTPos.le
  have hτ1 : ∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    hRatioSumLeNegPow.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
  refine TransferCertificate.le_mono_error2 (TransferCertificate.le_compose_of_mostly_eq (combine3 := liftAdd) h₁ h₂ (fun d => coord_add_shift_bijective d) hRatioSumNonneg hτ1 ?_ hModEstimate) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have hCardParamsEq : (Fintype.card (GridParameters Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) := by
      simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have hSqrtCardProduct : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((segmentDegree β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
      rw [hCardParamsEq, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hSqrtSumSqEq : Real.sqrt (∑ _x : GridParameters Φ β r, (5 * PrimePowerApproximation.lowDigitSum sc 2) ^ 2) =
        5 * PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have hKBoundComparison := bound_mono_tau hRatioSumNonneg hRatioSumLeNegPow hS0
    have hKBoundRatioSumNonneg : 0 ≤ ZeroEstimates.hKBound6 (∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold ZeroEstimates.hKBound6; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, hSqrtCardProduct, hSqrtSumSqEq]
    set A := Real.sqrt (Fintype.card (GridParameters Φ β r))
    set b : ℝ := (segmentDegree β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)]
    have he := hR.eNonneg2; have hΛ := hR.lambdaNonneg
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * ZeroEstimates.hKBound6 (∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S * A := by
      have hBMulLambdaNonneg : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * ZeroEstimates.hKBound6 (∑ _x : GridParameters Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left hKBoundComparison hBMulLambdaNonneg
        _ = (b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * PrimePowerApproximation.lowDigitSum sc 2 * A ≤ 5 * PrimePowerApproximation.lowDigitSum sc 8 * A := by
      have := mul_le_mul_of_nonneg_right hLowDigitSumLe (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * PrimePowerApproximation.lowDigitSum sc 8 + 10 * b * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * PrimePowerApproximation.lowDigitSum sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end ZetaTheory.SieveParams.WideScaleTransfer
