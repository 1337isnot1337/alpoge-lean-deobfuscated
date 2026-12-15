/- Reading edition
Establishes bounds for transformed graded families, verifies compatibility of weight
truncation and averaging with step profiles, and constructs two successive enlargements of
modular coordinates.
-/

module
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.T.ThresholdModulusLift
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem twenty_le_log_of_billion_le {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem log_radius_cost_le {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (hThetaNonneg7 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := twenty_le_log_of_billion_le hS₁
  have hS0 : 0 < S₁ := by linarith
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hRadiusBound8 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hSqrtTwoMulUPos : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hLogRatioLeTwiceLogS : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ hDeltaLower3]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ hDeltaLower3]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have hScaledSqrtTwoUNonneg : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem witt_inputs_of_modulus_transform {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ deltaR z R D o : ℝ} {θ : ℝ≥0}
    (hr : ApproxRegime S S₁ deltaR) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (hCardMulZLeSOne : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : StructuralData w (∀ α, ZMod (q α))} (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (PrimePowerApproximation.reweightedSumFamily θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * deltaR) := by
  have hS₁ := hr.hBase3
  have hS0 : 0 < S₁ := by linarith
  have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with huDef
  have hOneLeCardMulZ : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [huDef, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have hRadiusBound8 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, hRadiusBound8, hu2]; nlinarith
    nlinarith [h2]
  have hQCastPos2 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hQPrimePos : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (hQCastPos2 α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (hQPrimePos α).ne'),
      Real.log_prod (fun α _ => (hQCastPos2 α).ne'), Real.log_prod (fun α _ => (hQPrimePos α).ne'),
      mul_pow, hRadiusBound8, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (hQPrimePos α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have hThetaCastLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hThetaNonneg7 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have hScaleEstimate := log_radius_cost_le hS₁ hr.lo_le2 hThetaNonneg7 hr.hInvLeOne hThetaCastLeOne hu1 hsS
  have hL := twenty_le_log_of_billion_le hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have hRAux := hr.hHundredLe7
  have h1 := PrimePowerApproximation.pathApprox_thresholdLift (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold PrimePowerApproximation.reweightedSumFamily
  refine pathApprox_mono (pathApprox_comap _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem withinBounds_min_weights {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).withinBounds m k₀ k₁) (α : σ) : (cappedWeights θ P α).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hNonzero => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => hNonzero ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem to_bounded_step_cap {σ : Type} (θ : ℝ≥0) (P : σ → WeightSystem) (h η : ℝ) (α : σ) :
    (cappedWeights θ P α).toBoundedStep h η = fun j μ => min ((P α).toBoundedStep h η j μ) θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, cappedWeights]
  split_ifs <;> simp

theorem toBoundedStep_sub_const2 {σ : Type} (θ : ℝ≥0) (P : σ → WeightSystem) (h η : ℝ) (α : σ) :
    (excessWeights θ P α).toBoundedStep h η = fun j μ => (P α).toBoundedStep h η j μ - θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, excessWeights]
  split_ifs <;> simp

theorem approx_error_le_oOne {sc : InfiniteDepthScaling} (hT : 1 ≤ sc.T) : PrimePowerApproximation.thirdOrderTolerance sc ≤ o₁ sc := by
  unfold PrimePowerApproximation.thirdOrderTolerance o₁ PrimePowerApproximation.lowDigitSum
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem controlled_box_stack_sum_zero {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, StructuralData w (ZMod (Sum.elim q q' x))) :
    ControlledApprox (comap2 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (PrimeCoordinates.uniform_fibers_equiv _)
        (StructuralData.box (StructuralData.stack fun α => F (Sum.inl α)) (StructuralData.stack fun α => F (Sum.inr α)))) (StructuralData.stack F) 0 := by
  intro X hX
  obtain ⟨hXSpec, hI⟩ := (nondegenerate_family_iff (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨polar_of_firstMoment_eq_zero ((F x).mean _ (hXSpec x)), (F x).fix _ (hXSpec x)⟩
  have heq : (comap2 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (PrimeCoordinates.uniform_fibers_equiv _)
      (StructuralData.box (StructuralData.stack fun α => F (Sum.inl α)) (StructuralData.stack fun α => F (Sum.inr α)))).Y X = (StructuralData.stack F).Y X := by
    show _ = coneSum Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [boxSum_univ_sum_split hK hmem]
    rfl
  rw [heq, dist_self]

theorem transport_preserves_graded_family {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : CellStableFamily w sc q a) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) : PrimePowerApproximation.CellApproximationBounds (e ▸ ζ) ∧ (e ▸ ζ).toStructuralData = ζ.toStructuralData := by
  subst e; exact ⟨hζ, rfl⟩

theorem vanishingWeights_nonempty_congr {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.VanishingWeights sc Q a)) : Nonempty (w.VanishingWeights sc Q b) := by
  subst e; exact h

theorem within_bounds_average {P P' : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (hP' : P'.withinBounds m k₀ k₁) :
    WeightSystem.withinBounds (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨hFirst, h2', hTLe, hFourth⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hNonzero => ?_⟩
  · have := add_le_add (h1 k hab) (hFirst k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, hTLe i k hi]
  · by_cases h0 : P i k = 0
    · refine hFourth i k fun hEqZero => hNonzero ?_
      simp [h0, hEqZero]
    · exact h4 i k h0

theorem to_bounded_step_average (P P' : WeightSystem) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + P'.toBoundedStep h η) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem controlled_approx_mono4 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (he : e ≤ e') : ControlledApprox y y' e' := fun X hX => (h X hX).trans he

theorem controlled_trans {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ}
    (h : ControlledApprox y y' e) (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem exists_nat_exp_le_log_le {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem exists_two_larger_moduli {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (hLogQUpper4 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTPos]
    have := Real.exp_one_lt_d9
    have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans hTenLeTenPow hT)
  have hTPowEqExp : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hLogQNonneg : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have hQCastPos2 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [hLogQNonneg α])
  choose Q hQPos13 hQe hQl using fun α => exists_nat_exp_le_log_le (hx0 α)
  choose Q₂ hOneLeQTwo2 hQTwoEq2 hLogQTwoUpper using fun α => exists_nat_exp_le_log_le (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast hQPos13 α
  have hQTwoPos : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast hOneLeQTwo2 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [hLogQUpper4 α])
    linarith
  refine ⟨Q, Q₂, hQPos13, hOneLeQTwo2, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (hQCastPos2 α), hTPowEqExp]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (hQPos α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [hTPowEqExp]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := hQTwoEq2 α
  · rw [Real.le_log_iff_exp_le (hQPos α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (hQTwoPos α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (hQTwoEq2 α)
  · linarith [hLogQTwoUpper α, hxu α]

end ZetaTheory.GradedFamilyTransfer
