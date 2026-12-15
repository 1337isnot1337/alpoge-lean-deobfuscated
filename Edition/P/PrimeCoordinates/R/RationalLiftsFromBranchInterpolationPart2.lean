/- Reading edition
Combines integral approximations of renamed inputs with generic fiber interpolation to
construct rational lifts with explicit degree and reduction error bounds.
-/

module

public import P.PrimeCoordinates.T.TranslationChartEvaluationBoundsPart2
public import P.PrimeCoordinates.S.ScaleFilterRationalApproximationGoalsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem add_powers_le_power_sum_succ {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_fin_le_mul {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem dist_reduce_centered_le (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.restrictValue P y.center2) a ≤ |y.mean2| + dist (A.restrictValue P y) a := by
  have hc : dist (A.restrictValue P y.center2) (A.restrictValue P y) ≤ |y.mean2| := by
    calc _ ≤ dist y.center2 y := lipschitz_reduce P _ _
      _ = |y.mean2| := dist_centered_eq_abs_first_moment (mass_sub_eq_one A) y
  linarith [dist_triangle (A.restrictValue P y.center2) (A.restrictValue P y) a]

theorem abs_norm_sub_le_dist_pushforward {P : Nat.Primes} {lam η : ℝ} (S : ImportedHeightTransferSite (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |norm2 y - norm2 x| ≤ dist (A.restrictValue P y) (S.shiftIncrement x) := by
  rw [← (degree_reduce P y).2, ← (S.pushforward_firstMoment_and_norm x).2]
  exact abs_norm_sub_norm_le_dist _ _

theorem integer_step_fiber_estimate (hA : DegreeEstimates d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).mean2| ≤ 2) :
    let h := (nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))
    |h.mean2| ≤ 2 * k ∧ IsRat d h.center2 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := adapted_of_translation_charts (nodeIntegralSupportData z R hf hz) (fun _ => rfl) hQ
  have hh : h = (nodeIntegralSupportData z R hf hz).supportFiltration.eval2 (intPairToRat (Q, 1)) := (LocalModels.Data2.supportFiltration_eval_of_adapted _ off).symm
  have hAbsLeTwoK : |h.mean2| ≤ 2 * k := by
    rw [hh, LocalModels.Data2.supportFiltration_degree_eq_sum _ off.1]
    calc |∑ v, (z v).mean2| ≤ ∑ v, |(z v).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := sum_fin_le_mul hm
      _ = 2 * k := mul_comm _ _
  have hR : IsBoundedBy h (k * R) := by
    have := (grid_bounded_one_iff_integer_step.2 (LocalModels.Data2.supportFiltration_eval_boundedBy (nodeIntegralSupportData z R hf hz).toData2 off.1)).2
    rw [← hh] at this
    have e : (((nodeIntegralSupportData z R hf hz).toData2.degree2 : ℕ) : ℝ) = k * R := by
      simp [LocalModels.Data2.degree2, nodeIntegralSupportData, chartData]
    rwa [e] at this
  refine ⟨hAbsLeTwoK, IsRat.mono (IsRat.center2 hA (ArithmeticModel.finite_basic_data_fiber _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem eventually_level_tolerance_bounds (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in scaleFilter, √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.etaOfScale s.lam * (√(dyadicScale s.etaOfScale) / (16 * √n * √s.t)) ∧ s.etaOfScale ≤ 1 / √s.t := by
  filter_upwards [eventually_sqrt_variance_bounds, eventually_scale_pos, eventually_unitIntervalModel, eventually_mul_log_pow_le_lambda (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have hScaleTPos : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt hScaleTPos.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.etaOfScale s.lam * (√(dyadicScale s.etaOfScale) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.lamLower | exact hw.1 | linarith [hW.lamLower]
  · calc s.etaOfScale = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 hScaleTPos.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure FinitePlace2 (d : DegreeTheory A) {s : Sc} (𝒮 : StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : SampleDomain → ℤ
  Y : SampleDomain → ℤ
  hLocX : Loc X
  hLoc18 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  hRatOne : IsRat d y₁ (s.t + 1) D₁
  hRatTwo : IsRat d y₂ (s.t + 1) D₂
  hApproxFirst : GoodApprox 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolated j α) X
  lift₂ : GoodApprox 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → RenamingGroup
  E₁ : ∀ p : PowerOfTwoConstraints C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PowerOfTwoConstraints C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  exists_uniform_multiplier_of_lifts : ∀ p, Uniform2 (pair2 (E₁ p) (E₂ p))
  hat : ∀ p v, PrimePowerApproximation s (linearCombo (E₁ p) (E₂ p) (branchSpace k v)) (rename2 (g v) X) ∧ PrimePowerApproximation s (E₂ p) (rename2 (g v) Y)

abbrev FinitePlace2.x {s : Sc} {𝒮 : StructuralData A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : PowerOfTwoConstraints C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  component2 (𝒮 p).T j α (linearCombo (U.E₁ p) (U.E₂ p) (branchSpace k v)) (U.E₂ p)

private theorem isIntegerStep_smul_renaming (g : RenamingGroup) {z : A.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep z R) :
    LocalModels.IsIntegerStep (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem eventually_one_le_lo_le_lambda : ∀ᶠ s : Sc in scaleFilter, 1 ≤ lo s.etaOfScale s.lam ∧ lo s.etaOfScale s.lam ≤ s.lam := by
  filter_upwards [eventually_unitIntervalModel, eventually_scale_pos] with s hw hp
  exact ⟨by linarith [hw.lamLower, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem exists_log_nat_between : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.isFiniteBasic (z v)) ∧
      (∀ v, LocalModels.IsIntegerStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mean2| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + s.invLambdaPow 1) fun p => ∀ v,
        dist (A.restrictValue p.1 (z v)) ((𝒮 p).shiftIncrement (U.x p v)) ≤ lo s.etaOfScale s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := eventually_exists_integer_step_sum_lift hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_one_le_lo_le_lambda] with s hs hLoLe5
  have hlo : 0 ≤ lo s.etaOfScale s.lam := by linarith [hLoLe5.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hDFirst hDSecond
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.hRatOne U.hRatTwo hDFirst hDSecond
  refine ⟨fun v => U.g v • z, R, fun v => hf.modularAction _, fun v => isIntegerStep_smul_renaming _ hz, hR,
    fun v => by rw [(smul_preserves_law_moment _ _).2]; exact hm, sum_fin_le_mul fun v => (d.D_modularAction _ hf).trans_le hD, ?_⟩
  refine ((U.hApproxFirst.conj2 U.lift₂).conj2 good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [reduce_smul_action]
  refine shiftedStep_approx_rename (𝒮 p) hj hα U.hLocX U.hLoc18 (fun E E' hE hOtherE => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [component2, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_add]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' hOtherE]

theorem exists_analytic_tangent_curve (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm2 h * (∑ v, a v - norm2 h))) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p =>
        (∀ v, k * |a v - norm2 (U.x p v)| ≤ k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.restrictValue p.1 h) ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) (U.x p) Q)) ≤
          k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := exists_log_nat_between hA h₀
  obtain ⟨C₃, hCThreeBound⟩ := eventually_generic_fiber_degree_le hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, hCThreeBound, most_primes_node_evaluation_dist_le hA h₀ C₁, eventually_one_le_lo_le_lambda, eventually_scale_pos, eventually_mul_lambda_pow_le_J 1 2, eventually_mul_lambda_pow_le_J 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkLeLam hQ hQAux23 hα hDFirst hDSecond
  obtain ⟨hSqAddLe, hLe3, hLamPowLeJ⟩ := hp
  have hTwoLeLam : 2 ≤ s.lam := by linarith
  have hTwoLeJ : 2 ≤ s.J := by linarith
  have hHalfJSqLeJCube : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hDFirst.trans hHalfJSqLeJCube) (hDSecond.trans hHalfJSqLeJCube)
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKLeLamSq : (k : ℝ) ≤ s.lam ^ 2 := hkLeLam.trans (by nlinarith)
  obtain ⟨hAbsLeTwoK, hParam6⟩ := integer_step_fiber_estimate hA hf hz hQ hm
  have hDLeSumAddLogTerm : d.D ((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (norm2 ((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))).center2 * (∑ v, norm2 (z v).center2 -
        norm2 ((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))).center2)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hKLeLamSq hR
  have hSumDLeJFourth : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.etaOfScale s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have hJLeJCube : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hTwiceJCubeLeJFourth : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have hLamSqJSqLeJMulJSq : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))).center2, fun v => norm2 (z v).center2, hParam6.mono ?_ ?_, ?_⟩
  · have hKRLeLamMulLamSq : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have hTwiceLamLeLamCube : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have hTwiceLamCubeLeLamFourth : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have hLamMulSqEqCube : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.etaOfScale s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.etaOfScale s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := add_powers_le_power_sum_succ hTwoLeLam C₂ C₃
      have h2 : 1 ≤ k * lo s.etaOfScale s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [hDLeSumAddLogTerm, hD, key]
  · refine (good.conj2 (hF 𝒮 z R Q hf hz hQ hkLeLam hR hQAux23 hSumDLeJFourth)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have hKRealNonneg : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (abs_norm_sub_le_dist_pushforward (𝒮 p) (z v).center2 (U.x p v)).trans (dist_reduce_centered_le p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) hKRealNonneg
    · have e1 := dist_reduce_centered_le p.1 ((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1)))
        ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) (U.x p) Q))
      have e2 := hr (U.x p)
      have hGConsequence := sum_fin_le_mul hg
      have hKScaledErrorEq : (k : ℝ) * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem exists_rat_split_level_approx (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.residueRatio * Real.log Q + s.lam ^ C') ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement
        ((𝒮 p).T.interpolated j (α - 1 / k) (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.interpolated j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.invLambdaPow 1 + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := exists_analytic_tangent_curve hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, eventually_unitIntervalModel, eventually_scale_pos, eventually_mul_log_pow_le_lambda 2 κ, eventually_le_lambda 8, eventually_level_tolerance_bounds hn κ, eventually_goodPrimeCount_pos h₀]
    with s hC hw hp hκ hlLarge hb hLogPowLe
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hKLeLam hQ hQAux23 hα hα' hε hDFirst hDSecond
  obtain ⟨hSqAddLe, hLe3, hLamPowLeJ⟩ := hp
  obtain ⟨hb1, hb2, hLastBound⟩ := hb
  have hFiveLeKReal : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkLeLam : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.lamLower
  have hLoPos : 0 < lo s.etaOfScale s.lam := by linarith
  obtain ⟨h, a, hParam6, hConstructionBound⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) hkLeLam hQ hQAux23 ⟨by linarith, hα'⟩ hDFirst hDSecond
  set u := √(dyadicScale s.etaOfScale) / (16 * √(n : ℝ) * √s.t) with hu
  have hEpsSumLeSixteenth : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.etaOfScale s.lam * √(dyadicScale s.etaOfScale) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.etaOfScale s.lam * (ε₁ + ε₂)) ≤ lo s.etaOfScale s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε hLoPos.le
    have e2 : lo s.etaOfScale s.lam * √(dyadicScale s.etaOfScale) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.etaOfScale s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : PowerOfTwoConstraints C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.invLambdaPow 1 = s.lam⁻¹ := by simp [Sc.invLambdaPow]
  have hTotalErrorLtOne : ε₁ + ε₂ + 3 * s.invLambdaPow 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hlLarge
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := hConstructionBound.exists_of_lt_one hTotalErrorLtOne hLogPowLe
  have hH : norm2 h * (∑ v, a v - norm2 h) ≤ (1 + 3 / √s.t) * (k * lo s.etaOfScale s.lam ^ 2 * dyadicScale s.etaOfScale) :=
    shiftedStep_norm_defect_le (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.exists_uniform_multiplier_of_lifts p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) hLastBound hβ ha₀
      ((abs_norm_sub_le_dist_pushforward (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * lowerScaleNN s.etaOfScale s.lam)⁻¹ with hc
  have hCEqInvKLo : (c : ℝ) = ((k : ℝ) * lo s.etaOfScale s.lam)⁻¹ := by
    simp [hc, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le]
  have hKLoPos : 0 < (k : ℝ) * lo s.etaOfScale s.lam := by positivity
  refine ⟨c • h, (hParam6.smul hA c).mono ?_ ?_, hConstructionBound.mono le_rfl fun p hp => ?_⟩
  · rw [hCEqInvKLo]
    have : ((k : ℝ) * lo s.etaOfScale s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [hCEqInvKLo, mul_add, ← mul_assoc, inv_mul_cancel₀ hKLoPos.ne', one_mul]
    have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.etaOfScale s.lam)⁻¹ * (Real.log Q * (norm2 h * (∑ v, a v - norm2 h))) ≤
        s.residueRatio * Real.log Q := by
      rw [mul_left_comm, mul_comm s.residueRatio]
      refine mul_le_mul_of_nonneg_left ?_ hLogQNonneg
      rw [inv_mul_le_iff₀ hKLoPos, Sc.residueRatio]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.etaOfScale s.lam ^ 2 * dyadicScale s.etaOfScale) := hH
        _ = _ := by ring
    linarith
  · rw [ArithmeticModel.reduce_smul]
    have hd : dist (A.restrictValue p.1 h) ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) (U.x p) Q)) ≤
        k * lo s.etaOfScale s.lam * (ε₁ + ε₂ + 6 / lo s.etaOfScale s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := dist_rescaled_split_step_le (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.exists_uniform_multiplier_of_lifts p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.etaOfScale s.lam ≤ 12 * s.invLambdaPow 1 := by
      rw [hti, div_le_iff₀ hLoPos]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
