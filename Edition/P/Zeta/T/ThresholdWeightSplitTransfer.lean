/- Reading edition
Splits weight systems at a threshold and transfers valuation domination to the resulting
doubled coordinate family with a shorter logarithmic interval and increased error.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.T.ThresholdModulusLift
import P.Zeta.C.ControlledApproximationStability
import P.Zeta.A.ActionComparisonCalculus
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
import P.Zeta.W.WeightTruncationAndModulusGrowth

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private def isAdmissibleWeightMap (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def mapWeight (f : ℝ≥0 → ℝ≥0) (P : WeightSystem) : WeightSystem := fun j k => f (P j k)

private theorem bounded_step_map_weight {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : WeightSystem) (h η : ℝ) :
    (mapWeight f P).toBoundedStep h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, mapWeight]; split_ifs <;> simp [hf]

private theorem map_weight_within_bounds {f : ℝ≥0 → ℝ≥0} (hf : isAdmissibleWeightMap f) {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.withinBounds m k₀ k₁) : (mapWeight f P).withinBounds m k₀ k₁ := by
  obtain ⟨hFCondition, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k hNe => hs j k fun h0 => hNe ?_⟩
  · simp [mapWeight, hz j k hj, hFCondition]
  · simp [mapWeight, h0, hFCondition]

private theorem admissible_weight_map_min (θ : ℝ≥0) : isAdmissibleWeightMap fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem admissible_weight_map_tsub (θ : ℝ≥0) : isAdmissibleWeightMap fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem admissible_weight_map_half : isAdmissibleWeightMap fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem admissible_weight_map_average {g : ℝ≥0 → ℝ≥0} (hg : isAdmissibleWeightMap g) :
    isAdmissibleWeightMap fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def ceilExp (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem ceil_exp_pos2 (x : ℝ) : 0 < ceilExp x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem exp_le_ceil_exp (x : ℝ) : Real.exp x ≤ ceilExp x := Nat.le_ceil _

private theorem le_log_ceil_exp2 (x : ℝ) : x ≤ Real.log (ceilExp x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ceil_exp_pos2 x)]
  exact exp_le_ceil_exp x

private theorem ceil_exp_le_exp_add_one2 {x : ℝ} (hx : 0 ≤ x) : (ceilExp x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((ceilExp x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_ceil_exp_le_add_one2 {x : ℝ} (hx : 0 ≤ x) : Real.log (ceilExp x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast ceil_exp_pos2 x)]
  exact ceil_exp_le_exp_add_one2 hx

private theorem graded_family_cast_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : CellStableFamily w sc n a) : (cast (congrArg (CellStableFamily w sc n) e) ζ).toStructuralData = ζ.toStructuralData := by
  subst e; rfl

private theorem good_approx_cast_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : CellStableFamily w sc n a) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) :
    PrimePowerApproximation.CellApproximationBounds (cast (congrArg (CellStableFamily w sc n) e) ζ) := by
  subst e; exact hζ

private theorem comap_box_stacks_eq_stack_eval {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, StructuralData w (ZMod (Sum.elim q q' s)))
    (X : SampleDomain → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : Uniform2 X) :
    (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _)
      (StructuralData.box (StructuralData.stack fun α => F (Sum.inl α)) (StructuralData.stack fun α => F (Sum.inr α)))).Y X =
        (StructuralData.stack F).Y X := by
  obtain ⟨hCoordNondegenerate, hCoordIndep⟩ := nondegenerate_family_iff.1 (show Uniform2 fun ω s => X ω s from hX)
  have hPolarAndFixed : ∀ s, InFixedPolar ((F s).Y fun o => X o s) ∧ Invariant2 (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F s).mean _ (hCoordNondegenerate s)), (F s).fix _ (hCoordNondegenerate s)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_flatSubcone_of_indep hCoordIndep hPolarAndFixed
  exact (boxSum_univ_sum_split hK hxK).symm

theorem exists_threshold_split_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (Sum.elim (cappedWeights θ P) (excessWeights θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * deltaR) (ε + o₁ sc),
        s'.y = PrimePowerApproximation.reweightedSumFamily θ q' s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (Sum.elim (cappedWeights θ P) (excessWeights θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR θ q' _ hT _ hS hP hPAux hz hZAux hcz hr hR
    hCzLe hD hLogQUpper4 hLoBound5 _ hBoundTrans hQBound31 hThetaLeOne hqScaledLe hQPrimePos3 hσ1 hRS s
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    have := Real.exp_one_lt_d9
    have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have hTenLeT : (10 : ℝ) ≤ sc.T := hTenLeTenPow.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := hLoBound5; push_cast at this; linarith
  have hThetaLeOne2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hZAux) hcz
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeQPrime : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQUpper4 α]
  have hQPrimeLeQ : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
    have := hqScaledLe α
    nlinarith [hOneLeQPrime α]
  have hLogQPrimeBound : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [hOneLeQPrime α]) (hQPrimeLeQ α)).trans (hLogQUpper α)
  have hForLogGeLo : ∀ f, isAdmissibleWeightMap f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.VanishingWeights sc n fun j μ => f ((P α).toBoundedStep h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← bounded_step_map_weight hf.1 (P α) h η]; exact (hS _ (map_weight_within_bounds hf (hP α))).1 n h1 h2
  have hForLogGeZc : ∀ f, isAdmissibleWeightMap f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : CellStableFamily w sc n (fun j μ => f ((P α).toBoundedStep h η j μ)), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro f hf α n _ h1 h2
    rw [← bounded_step_map_weight hf.1 (P α) h η]; exact (hS _ (map_weight_within_bounds hf (hP α))).2 n h1 h2
  have hExistsStepApprox : ∀ α, ∃ ζ : CellStableFamily w sc (q α) ((cappedWeights θ P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ :=
    fun α => (hS _ (map_weight_within_bounds (admissible_weight_map_min θ) (hP α))).2 (q α) (hPAux α) (hLogQUpper α)
  have hcc : ∀ α, ∃ ζ : CellStableFamily w sc (q' α) ((excessWeights θ P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ :=
    fun α => (hS _ (map_weight_within_bounds (admissible_weight_map_tsub θ) (hP α))).2 (q' α) (hQPrimePos3 α) (hLogQPrimeBound α)
  choose hLower7 hLowerApprox2 using hExistsStepApprox
  choose zeta6 hHalfApprox using hcc
  have hCappedStepEq : ∀ α, (cappedWeights θ P α).toBoundedStep h η = fun j μ => min ((P α).toBoundedStep h η j μ) θ :=
    fun α => bounded_step_map_weight (f := fun x => min x θ) (by simp) (P α) h η
  have hShiftedStepEq : ∀ α, (excessWeights θ P α).toBoundedStep h η = fun j μ => (P α).toBoundedStep h η j μ - θ :=
    fun α => bounded_step_map_weight (f := fun x => x - θ) (by simp) (P α) h η
  let stepApprox : ∀ s : σ ⊕ σ, CellStableFamily w sc (Sum.elim q q' s) ((Sum.elim (cappedWeights θ P) (excessWeights θ P) s).toBoundedStep h η) :=
    fun s => Sum.rec (motive := fun s =>
      CellStableFamily w sc (Sum.elim q q' s) ((Sum.elim (cappedWeights θ P) (excessWeights θ P) s).toBoundedStep h η)) hLower7 zeta6 s
  have hStepApproxValid : ∀ s, PrimePowerApproximation.CellApproximationBounds (stepApprox s) := fun s =>
    Sum.rec (motive := fun s => PrimePowerApproximation.CellApproximationBounds (stepApprox s)) hLowerApprox2 hHalfApprox s
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hMNonneg : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hOneLeQ α)) (by linarith))
  have hLoLeM : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogQUpper4 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨scaleQ, hQf⟩ : ∃ scaleQ : σ → ℕ, ∀ α, scaleQ α = ceilExp (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨scaleN, hScaleNDef⟩ : ∃ scaleN : σ → ℕ, ∀ α, scaleN α = ceilExp (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (scaleQ α) := fun α => ⟨by rw [hQf]; exact (ceil_exp_pos2 _).ne'⟩
  have : ∀ α, NeZero (scaleN α) := fun α => ⟨by rw [hScaleNDef]; exact (ceil_exp_pos2 _).ne'⟩
  have hExpTenLogT : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hTPos]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ scaleQ α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hOneLeQ α]), hExpTenLogT]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ ceilExp (M α) := exp_le_ceil_exp _
  have hMLeLogScaleQ : ∀ α, M α ≤ Real.log (scaleQ α) := fun α => by rw [hQf]; exact le_log_ceil_exp2 _
  have hLogScaleQLeMSucc : ∀ α, Real.log (scaleQ α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_ceil_exp_le_add_one2 (hMNonneg α)
  have hQ₂ : ∀ α, (scaleQ α : ℝ) * sc.T ^ 10 ≤ scaleN α := fun α => by
    rw [hQf, hScaleNDef]
    calc (ceilExp (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [hExpTenLogT]; exact mul_le_mul_of_nonneg_right (ceil_exp_le_exp_add_one2 (hMNonneg α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ ceilExp (M α + 10 * Real.log sc.T + 1) := exp_le_ceil_exp _
  have hLogScaleNLower : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (scaleN α) := fun α => by
    rw [hScaleNDef]; exact le_log_ceil_exp2 _
  have hLogScaleNUpper : ∀ α, Real.log (scaleN α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [hScaleNDef]
    have := log_ceil_exp_le_add_one2 (x := M α + 10 * Real.log sc.T + 1) (by linarith [hMNonneg α])
    linarith
  have hLoLeLogScaleQ : ∀ α, lo ≤ Real.log (scaleQ α) := fun α => (hLoLeM α).trans (hMLeLogScaleQ α)
  have hLogScaleQLeUAdd : ∀ α, Real.log (scaleQ α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogScaleQLeMSucc α, hMU α]
  have hLoLeLogScaleN : ∀ α, lo ≤ Real.log (scaleN α) := fun α => by linarith [hLoLeM α, hLogScaleNLower α]
  have hLogScaleNLeUAdd : ∀ α, Real.log (scaleN α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogScaleNUpper α, hMU α]
  have hApproxBoundLeO : PrimePowerApproximation.thirdOrderTolerance sc ≤ o₁ sc := by
    unfold PrimePowerApproximation.thirdOrderTolerance o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  choose residualFamily hResidualFamily using fun α => hForLogGeZc _ (admissible_weight_map_tsub θ) α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyLeft hFamilyBound4 using fun α => hForLogGeZc _ admissible_weight_map_half α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyRight hFamilyBoundAux using fun α =>
    hForLogGeZc _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyAux3 hFamilyProps using fun α =>
    hForLogGeZc _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (q α) (hPAux α) (hLogQUpper α)
  have hn2 := PrimePowerApproximation.thresholdLift_approx_box (q := q) (q' := q') (Q := scaleQ) hQBound31 hThetaLeOne hT hcard s.ζ
    (fun α => cast (congrArg (CellStableFamily w sc (q α)) (hCappedStepEq α)) (hLower7 α))
    (fun α => cast (congrArg (CellStableFamily w sc (q' α)) (hShiftedStepEq α)) (zeta6 α)) residualFamily s.good
    (fun α => good_approx_cast_weights (hCappedStepEq α) (hLower7 α) (hLowerApprox2 α)) (fun α => good_approx_cast_weights (hShiftedStepEq α) (zeta6 α) (hHalfApprox α)) hResidualFamily
    hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps hqScaledLe hQ (fun α => (hLogScaleQLeUAdd α).trans hBoundTrans)
    (fun α => ⟨(hS _ (hP α)).1 (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_min θ) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_tsub θ) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α)⟩)
    (fun α => ⟨hForLogGeLo _ admissible_weight_map_half α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α)⟩)
    scaleN hQ₂ (fun α => (hLogScaleNLeUAdd α).trans hBoundTrans)
    (fun α => hForLogGeLo _ (admissible_weight_map_min θ) α (scaleN α) (hLoLeLogScaleN α) (hLogScaleNLeUAdd α))
  rw [show (StructuralData.stack fun α => (cast (congrArg (CellStableFamily w sc (q α)) (hCappedStepEq α)) (hLower7 α)).toStructuralData) =
      StructuralData.stack fun α => (hLower7 α).toStructuralData from congrArg StructuralData.stack (funext fun α => graded_family_cast_weights (hCappedStepEq α) (hLower7 α)),
    show (StructuralData.stack fun α => (cast (congrArg (CellStableFamily w sc (q' α)) (hShiftedStepEq α)) (zeta6 α)).toStructuralData) =
      StructuralData.stack fun α => (zeta6 α).toStructuralData from congrArg StructuralData.stack (funext fun α => graded_family_cast_weights (hShiftedStepEq α) (zeta6 α))] at hn2
  have hSqrtSumCardEq : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hOneLeSqrtTwo : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have hStepApproxRelation : ControlledApprox (PrimePowerApproximation.reweightedSumFamily θ q' s.y) (StructuralData.stack fun s => (stepApprox s).toStructuralData)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : Uniform2 fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      nondegenerate_comp_balanced (PrimeCoordinates.uniform_fibers_equiv _) X hX
    have a1 := PrimePowerApproximation.ControlledApprox.thresholdLift θ (q' := q') s.controlled_approx_of_same_point _ heX
    have a2 := hn2 _ heX
    rw [← comap_box_stacks_eq_stack_eval (q := q) (q' := q') (fun s => (stepApprox s).toStructuralData) X hX]
    change dist ((PrimePowerApproximation.thresholdLift θ q' s.y).Y _)
      ((StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (zeta6 α).toStructuralData)).Y _) ≤ _
    refine (dist_triangle _ ((PrimePowerApproximation.thresholdLift θ q' (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have hEpsSqrtCardNonneg : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have hSqrtCardNonneg := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [hSqrtSumCardEq]
    nlinarith [mul_le_mul_of_nonneg_right hApproxBoundLeO hSqrtCardNonneg, mul_nonneg (sub_nonneg.2 hOneLeSqrtTwo) hEpsSqrtCardNonneg,
      mul_nonneg (sub_nonneg.2 hOneLeSqrtTwo) (mul_nonneg ho₁ hSqrtCardNonneg)]
  refine ⟨⟨stepApprox, hStepApproxValid, PrimePowerApproximation.reweightedSumFamily θ q' s.y, ?_, hStepApproxRelation⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact GradedFamilyTransfer.witt_inputs_of_modulus_transform hr hThetaLeOne hZAux hz hQPrimeLeQ hCzLe hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, boundedStepFamily h η P α m μ ≤ 1 := by
      intro α j μ; simp only [boundedStepFamily, WeightSystem.toBoundedStep]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := PrimePowerApproximation.dominates_thresholdLift_split hT hcard hBoundTrans hThetaLeOne hQBound31 hp hqScaledLe hLogQUpper4 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_min θ) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_tsub θ) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ admissible_weight_map_half α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => hForLogGeZc _ (admissible_weight_map_tsub θ) α (q' α) (hQPrimePos3 α) (hLogQPrimeBound α)) hA
    have heq : boundedStepFamily h η (Sum.elim (cappedWeights θ P) (excessWeights θ P)) =
        Sum.elim (fun α m μ => min (boundedStepFamily h η P α m μ) θ) fun α m μ => boundedStepFamily h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact hCappedStepEq α
      | inr α => exact hShiftedStepEq α
    have hLowDigitSumLeO : PrimePowerApproximation.lowDigitSum sc 4 ≤ o₁ sc := by
      unfold o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact TransferCertificate.le_mono_error2 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ZetaTheory.WeightedStepFiberCompatibility
