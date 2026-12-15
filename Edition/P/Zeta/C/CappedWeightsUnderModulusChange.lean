/- Reading edition
Combines weight transformation and rounding estimates to transfer local approximation data
and dominance to capped weights under a change of modulus.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.C.CappedProfileValuationTransfer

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

private theorem change_modulus_radius_bounds {c z S₁ deltaR θ : ℝ} (hcz : 1 ≤ c * z) (hCzLe : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ deltaR) (hThetaLower7 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hδ
  have hThreeLeLogS : 3 ≤ Real.log S₁ := three_le_log_of_large_scale hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have hOneLeT : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have hTPos2 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have hSqrtTwoLe : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have hSqrtTwoPos : 0 < √2 := by positivity
  have hLogSqrtTwoLe : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hCzLe
  have hLogTLe2 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log hTPos2 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / deltaR ≤ S₁ := by
    rw [div_le_iff₀ hDeltaLower3]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / deltaR) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / deltaR ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / deltaR) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul hSqrtTwoPos.ne' hTPos2.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) hSqrtTwoLe hSqrtTwoPos.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have hMainBound : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg hTPos2.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hLEq : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have hLogULe : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_31622_le
      linarith
    have hLNonneg : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hLNonneg
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [hLEq]; have := mul_le_mul_of_nonneg_left hLogULe (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have hQuadNonneg : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have hS1Eq : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem graded_family_cast_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : CellStableFamily w sc n a) : (cast (congrArg (CellStableFamily w sc n) e) ζ).toStructuralData = ζ.toStructuralData := by
  subst e; rfl

private theorem good_approx_cast_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : CellStableFamily w sc n a) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) :
    PrimePowerApproximation.CellApproximationBounds (cast (congrArg (CellStableFamily w sc n) e) ζ) := by
  subst e; exact hζ

theorem change_modulus_capped_weights : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (cappedWeights θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * deltaR) (ε + o₁ sc),
        s'.y = changeModulus θ q' s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (cappedWeights θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR θ q' _ hT _ hS hP hPAux hz hZAux hcz hr hR
    hCzLe hD hLogQAdd hLoBound6 _ hBoundLe3 hParam10 hThetaLeOne _ hqScaledLe hLevelBound12 _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at hLoBound6; linarith
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hOneLeT2 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]; have := Real.exp_one_lt_d9
    have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have hTenLeT : (10 : ℝ) ≤ sc.T := hTenLeTenPow.trans hT.1
    linarith
  have hThetaLeOne2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hZAux) hcz
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeQPrime : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQAdd α]
  have hqLe : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT2; have := (hqScaledLe α).1
    nlinarith [hOneLeQPrime α]
  have hLogQPrimeBound : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [hOneLeQPrime α]) (hqLe α)).trans (hLogQUpper α)
  have hForLogGeLo : ∀ f, isAdmissibleWeightMap f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.VanishingWeights sc n fun j μ => f ((P α).toBoundedStep h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← bounded_step_map_weight hf.1 (P α) h η]; exact (hS _ (map_weight_within_bounds hf (hP α))).1 n h1 h2
  have hForLogGeZc : ∀ f, isAdmissibleWeightMap f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : CellStableFamily w sc n (fun j μ => f ((P α).toBoundedStep h η j μ)), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro f hf α n _ h1 h2
    rw [← bounded_step_map_weight hf.1 (P α) h η]; exact (hS _ (map_weight_within_bounds hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : CellStableFamily w sc (q α) ((cappedWeights θ P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ :=
    fun α => (hS _ (map_weight_within_bounds (admissible_weight_map_min θ) (hP α))).2 (q α) (hPAux α) (hLogQUpper α)
  choose ζ' hζ' using hc'
  have hCappedStepEq : ∀ α, (cappedWeights θ P α).toBoundedStep h η = fun j μ => min ((P α).toBoundedStep h η j μ) θ :=
    fun α => bounded_step_map_weight (f := fun x => min x θ) (by simp) (P α) h η
  choose upperFamily hRangeAux3 using fun α => hForLogGeZc _ (admissible_weight_map_tsub θ) α (q' α) (hLevelBound12 α) (hLogQPrimeBound α)
  choose residualFamily hResidualFamily using fun α => hForLogGeZc _ (admissible_weight_map_tsub θ) α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyLeft hFamilyBound4 using fun α => hForLogGeZc _ admissible_weight_map_half α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyRight hFamilyBoundAux using fun α =>
    hForLogGeZc _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (q α) (hPAux α) (hLogQUpper α)
  choose hFamilyAux3 hFamilyProps using fun α =>
    hForLogGeZc _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (q α) (hPAux α) (hLogQUpper α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hMNonneg : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hOneLeQ α)) (by linarith))
  have hLoLeM : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogQAdd α]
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
    rw [hScaleNDef]; have := log_ceil_exp_le_add_one2 (x := M α + 10 * Real.log sc.T + 1) (by linarith [hMNonneg α])
    linarith
  have hLoLeLogScaleQ : ∀ α, lo ≤ Real.log (scaleQ α) := fun α => (hLoLeM α).trans (hMLeLogScaleQ α)
  have hLogScaleQLeUAdd : ∀ α, Real.log (scaleQ α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogScaleQLeMSucc α, hMU α]
  have hLoLeLogScaleN : ∀ α, lo ≤ Real.log (scaleN α) := fun α => by linarith [hLoLeM α, hLogScaleNLower α]
  have hLogScaleNLeUAdd : ∀ α, Real.log (scaleN α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogScaleNUpper α, hMU α]
  have hLowDigitSum2 : PrimePowerApproximation.thirdOrderTolerance sc ≤ o₁ sc := by
    unfold PrimePowerApproximation.thirdOrderTolerance o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT2 (by norm_num)
  have hLowSumLe : PrimePowerApproximation.lowDigitSum sc 3 ≤ o₁ sc := hLowDigitSum2
  have hn2 := PrimePowerApproximation.controlled_approx_change_modulus_stack (q := q) (q' := q') (Q := scaleQ) hParam10 hThetaLeOne hT hcard s.ζ
    (fun α => cast (congrArg (CellStableFamily w sc (q α)) (hCappedStepEq α)) (ζ' α)) upperFamily residualFamily s.good
    (fun α => good_approx_cast_weights (hCappedStepEq α) (ζ' α) (hζ' α)) hRangeAux3 hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps
    (fun α => (hqScaledLe α).1) hQ (fun α => (hLogScaleQLeUAdd α).trans hBoundLe3)
    (fun α => ⟨(hS _ (hP α)).1 (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_min θ) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_tsub θ) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α)⟩)
    (fun α => ⟨hForLogGeLo _ admissible_weight_map_half α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α),
      hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (scaleQ α) (hLoLeLogScaleQ α) (hLogScaleQLeUAdd α)⟩)
    scaleN hQ₂ (fun α => (hLogScaleNLeUAdd α).trans hBoundLe3)
    (fun α => hForLogGeLo _ (admissible_weight_map_min θ) α (scaleN α) (hLoLeLogScaleN α) (hLogScaleNLeUAdd α))
  refine ⟨⟨ζ', hζ', changeModulus θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := ControlledApprox.changeModulus θ q' s.controlled_approx_of_same_point X hX; have a2 := hn2 X hX
      have a3 := s.controlled_approx_of_same_point X hX
      have hpi : (StructuralData.stack fun α => (cast (congrArg (CellStableFamily w sc (q α)) (hCappedStepEq α)) (ζ' α)).toStructuralData) =
          StructuralData.stack fun α => (s.ζ α).toStructuralData := congrArg StructuralData.stack (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (changeModulus θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((changeModulus θ q' s.y).Y X)
          ((changeModulus θ q' (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X)
        have t2 := dist_triangle ((changeModulus θ q' s.y).Y X) ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X) (s.y.Y X)
        rw [dist_comm ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.hBase3])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
      have hDeltaLower3 : 0 ≤ deltaR := le_trans (div_nonneg zero_le_one (by linarith [hr.hBase3])) hr.lo_le2
      exact TransferCertificate.pathApprox_mono s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) hDeltaLower3)) X hX
    have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hOneLeCardMulZ : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := change_modulus_radius_bounds hOneLeCardMulZ hCzLe hr.hBase3 hr.lo_le2 θ.coe_nonneg hThetaLeOne2
    have hS1Pos : 0 < S₁ := by linarith [hr.hBase3]
    have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hr.lo_le2
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have hOneLeS0 : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hS0Le : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.hBase3])
        _ = S₁ := Real.sqrt_sq hS1Pos.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have hqNe : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [hOneLeQ α] : (0 : ℝ) < q α).ne'
      have hqPrimeNe : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [hOneLeQPrime α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => hqNe α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => hqPrimeNe α),
        Real.log_prod (fun α _ => hqNe α), Real.log_prod (fun α _ => hqPrimeNe α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [hOneLeQPrime α]) (hqLe α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have hDLeScaledS : D ≤ S / 10 ^ 9 := by have := hr.hHundredLe7; linarith
    have hTransfer := TransferCertificate.pathApprox_changeModulus hr θ (by linarith [hr.hBase3] : (θ : ℝ) ≤ S₁) q' hOneLeS0 hS0Le hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / deltaR)) + 10 ≤ S₁) hDLeScaledS s.rat
    exact TransferCertificate.pathApprox_mono hTransfer (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right hThetaLeOne2 hDeltaLower3.le])
  · intro X hX
    have a1 := ControlledApprox.changeModulus θ q' s.controlled_approx_of_same_point X hX; have a2 := hn2 X hX
    rw [show (StructuralData.stack fun α => (cast (congrArg (CellStableFamily w sc (q α)) (hCappedStepEq α)) (ζ' α)).toStructuralData) =
      StructuralData.stack fun α => (ζ' α).toStructuralData from congrArg StructuralData.stack (funext fun α => graded_family_cast_weights (hCappedStepEq α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((changeModulus θ q' s.y).Y X)
      ((changeModulus θ q' (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X)
    nlinarith [mul_le_mul_of_nonneg_right hLowSumLe hsq]
  · intro δ hA
    have hp : ∀ α m μ, boundedStepFamily h η P α m μ ≤ 1 := by
      intro α j μ; simp only [boundedStepFamily, WeightSystem.toBoundedStep]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := PrimePowerApproximation.dominates_valuation_change_modulus hT hcard hBoundLe3 hThetaLeOne hParam10 hp (fun α => (hqScaledLe α).1) hLogQAdd s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_min θ) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_tsub θ) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ admissible_weight_map_half α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_min θ)) α (Q α) (hl α).1 (hl α).2,
        hForLogGeLo _ (admissible_weight_map_average (admissible_weight_map_tsub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => hForLogGeZc _ (admissible_weight_map_tsub θ) α (q' α) (hLevelBound12 α) (hLogQPrimeBound α)) hA
    have heq : boundedStepFamily h η (cappedWeights θ P) = fun α m μ => min (boundedStepFamily h η P α m μ) θ := funext hCappedStepEq
    have hLowDigitSum2 : PrimePowerApproximation.lowDigitSum sc 4 ≤ o₁ sc := by
      unfold o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT2 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact TransferCertificate.le_mono_error2 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ZetaTheory.WeightedStepFiberCompatibility
