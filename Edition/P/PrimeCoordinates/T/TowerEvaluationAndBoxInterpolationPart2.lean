/- Reading edition
Constructs bounded filtrations of finite degree approximating tower expressions at integer
evaluations and derives error bounds for interpolation of translated box data.
-/

module

public import P.PrimeCoordinates.S.StrictMinimizerEvaluationSplittingPart3
import P.PrimeCoordinates.P.PrimePowerApproximationEventualPart2
import P.PrimeCoordinates.R.RoundedFiltrationInterpolationPart2
import P.PrimeCoordinates.E.EvaluationTransferFromApproximableFamilies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone EventMeasure

private theorem fin_int_cast_injective_of_le_char (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem eventually_exists_line_eval_approx (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (L : EvaluationTransfer W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    ∃ χ : Filtration2 L.S, IsBoundedBy χ (s.lam ^ 2) ∧ L.totalDegree2 χ ≠ ∞ ∧ (L.totalDegree2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalAt (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (linearCombo E₁ E₂ i) ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [eventually_constrained_trunc_error_le n C₀, eventually_mul_log_pow_le_lambda 2 2, eventually_scale_pos, eventually_variance_and_scale_le] with s hDistBound2 hl hpos hAdmissible22
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, hLe3, hTJ⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have hKLeP : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (hTJ.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have hThreeLeK : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have hKLeTwoLam : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have hRLe : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have hRLeLamSq : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(dyadicScale s.etaOfScale) ≤ 1 / 10 := (Real.sqrt_le_sqrt hAdmissible22.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, hChiProp, hChiBound, hCharProperty, hChiSpec⟩ := exists_bounded_integer_interpolant L (p.1 : ℕ) (k := k) (by omega) (fin_int_cast_injective_of_le_char _ _ hKLeP)
    (fun i : ℤ => T.q j (linearCombo E₁ E₂ i) ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E₂) R (τ := s.invLambdaPow 17) (β := 7 / 10)
    (fun i => hDistBound2 p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using hRLeLamSq.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.q_row_interpolation_dist_le j hj k _ i E₁ E₂ hThreeLeK (fin_int_cast_injective_of_le_char _ _ hKLeP) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.invLambdaPow 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, hChiProp.mono hRLeLamSq, hChiBound, hCharProperty.trans ?_, fun i => (hChiSpec i).trans (by linarith)⟩
  have := mul_le_mul hKLeTwoLam (pow_le_pow_left₀ (Nat.cast_nonneg R) hRLe 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem eventually_shifted_companion_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale)
    (L : EvaluationTransfer W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) (Y : SampleDomain → ZMod q')
    (E : SampleDomain → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : Filtration2 L.S), TaggedSlotIndex T j δ yo → Uniform2 X → Uniform2 E → Indep X (pair2 Y E) → Invariant2 E y →
    dist y (upperScaleNN s.etaOfScale s.lam • T.G j E) ≤ s.invLambdaPow 17 →
    (∀ v ≤ s.floorJPower C₀ + 1, prob (fun ω => upper_companion p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      upper_companion p.1 n (shift2 X (fun ω => v * lift2 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.floorJPower C₀ + 1) => yo (shift2 X fun ω => ((i : ℕ) + 1 : ℕ) * lift2 Y ω) ⊞₂ y
    (∀ i, IsBoundedBy (z i) (s.lam ^ 5) ∧ norm2 (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.IsStrictMinimizer (castSuccIndex _) (s.invLambdaPow 16) z ξ →
    IsBoundedBy ξ (s.lam ^ 5) → TaggedSlotIndex T j (δ + s.invLogPow a * s.lam) (orbitExtension X (stabilizerProj X (L.evalAt 0 ξ))) := by
  filter_upwards [eventually_minimizer_transfer, eventually_cast_succ_frequency_bound h₀, eventually_exists_line_eval_approx n h₀, eventually_constrained_trunc_error_le n C₀, eventually_tower_dist_le_one n C₀,
      eventually_gaussian_trunc_error_le, eventually_log_budget_le n h₀ (ex n 0 + 1), eventually_variance_and_scale_le, eventually_exception_rate_bounds, eventually_sqrt_error_le_scaled_bound a, eventually_exception_rate_dominates, eventually_scale_pos,
      eventually_mul_log_pow_le_lambda 2 2]
    with s hPartition9 hPoint13 hApprox33 hClosed4 hTower8 hhi hLogBound28 hAdmissible22 hParams12 hShift15 hRadius9 hpos hScaleAux24
  intro p W _ T L j hj q' X Y E yo δ y ξ hShiftLift2 hX hE hEBound hfy hy hwr z hz hZProp hZBound
  obtain ⟨-, hHiCoe2⟩ := hAdmissible22
  obtain ⟨-, hAuxBound, -, hCoordBound10, -⟩ := hParams12
  obtain ⟨hRadiusPos6, -, -⟩ := hRadius9
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have hLamPowMono : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.floorJPower C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have hYEFixed : Invariant2 (pair2 Y E) y := hfy.mono snd_factors_through_pair
  have hZFixed : ∀ i, Invariant2 (pair2 X (pair2 Y E)) (z i) := fun i =>
    fixed_box ((hShiftLift2.eqv.perm_apply_eq_of_fixes_torsion (shift_nondegenerate_indep hX hEBound (f i)).1).mono (shift_determined_by_pair (f i))) (hYEFixed.mono snd_factors_through_pair)
  have hsplit : IsSplitAlong L _ _ _ _ _ _ z _ :=
    hPartition9 W L _ _ _ z ξ (hPoint13 p) (fun i => ⟨hZFixed i, hz i⟩) hZProp hZBound
  have hu : Invariant2 (pair2 X (pair2 Y E)) (L.evalAt 0 ξ) := fixed_by_stabilizer_eval_minimizer L hRadiusPos6.le hZFixed hZProp 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have hLamTCast : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have hCoeTSq : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(orbit_extension_eqv_and_base hX (fixed_proj X _)).1, fun X' hX' F hF hFAux => ?_, fun F F' hF => ?_⟩
  · have bound := approx_shift_invariant_of_transfer (ε := Prod.snd) hj hShiftLift2 hX hEBound hE
      (fun i : Fin (s.floorJPower C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (hLamTCast.trans_le (lt.trans (hLamPowMono (by norm_num))))
      (fun E₁ E₂ c => hClosed4 p W T j hj _ hLamTCast.ge (hLamTCast.trans_le (lt.trans (hLamPowMono (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hNear => by
        obtain ⟨χ, hχ, hfin, hChiNear, hControlledApprox⟩ := hApprox33 p W T L j hj E₁ E₂ hNear
        exact ⟨χ, hχ.mono (hLamPowMono (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left hChiNear hRadiusPos6.le).trans hAuxBound, hControlledApprox⟩)
      (fun i => hwr _ i.2) (hTower8 p W T j hj) X' hX' F hF hFAux
    linarith
  · have hProdLeLamPow : (upperScaleNN s.etaOfScale s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [hCoeTSq]
      nlinarith [mul_le_mul_of_nonneg_right hHiCoe2 (sq_nonneg s.t), hLamPowMono (show 2 ≤ 5 by norm_num)]
    have bound := approx_le_partition_of_transfer hShiftLift2 hX hEBound f hYEFixed hu hsplit hProdLeLamPow (by linarith) (fun X' hX' => by
      refine hhi _ _ (gaussian_moments_partitionElement hX'.1) (by rw [hCoeTSq]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := hLogBound28 (ex n j + 1) (by unfold ex; omega)
      rw [normFromZero_partitionElement_sq hX'.1, hX'.H, ZMod.card, hCoeTSq]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem eventually_box_interpolation_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (target3 : ResidueClosureModel p.1) (S : ImportedHeightTransferSite target3 n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (B : Box (s.budget n C₀ (ex n j + 1)) (s.budget n C₀ (ex n j)))
    (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (anchor : target3.M.F),
    TaggedSlotIndex S.T j δ yo → IsBoundedBy (yo B.X) R → norm2 (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.exceptionRateNNReal 16 →
    (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 → IsDiscreteBounded anchor (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16) →
    (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist anchor (S.shiftIncrement (yo B.X ⊞₂ upperScaleNN s.etaOfScale s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ∧ IsBoundedBy u (R + 2 * s.lam * s.t) ∧
      TaggedSlotIndex S.T j (δ + s.invLogPow a * s.lam) (orbitExtension B.X (stabilizerProj B.X u)) ∧
      ∀ σ, Function.Injective (castSuccIndex (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (genericFiberPoint target3.mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • anchor) σ 0) (S.shiftIncrement u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [eventually_shifted_companion_estimate n h₀ a, eventually_exists_indep_box_approx n h₀, eventually_cast_succ_frequency_bound h₀, eventually_gaussian_trunc_error_le, eventually_variance_and_scale_le, eventually_exception_rate_bounds,
      eventually_exception_rate_dominates, eventually_scale_pos, eventually_le_log n]
    with s hStep23 hExistsBase2 hPoint13 hhi hAdmissible22 hParams12 hRadius9 hpos htBound6
  intro p target3 S j hj B yo δ R e r anchor hShiftLift2 hR hRNonneg hRStep hrFourth hzb hControlledApprox
  have := S.dense
  obtain ⟨hw, hHiCoe2⟩ := hAdmissible22
  obtain ⟨hLamEq, -, hMulAux3, hCoordBound10, hRProp⟩ := hParams12
  obtain ⟨hRadiusPos6, -, hπ⟩ := hRadius9
  obtain ⟨hTEq, hLe3, htJ⟩ := hpos
  rw [hLamEq] at hRStep hrFourth
  obtain ⟨hRadiusBound5, hRSpec⟩ := hRProp r hrFourth
  obtain ⟨E, hE, hXE, hEProp, hwr⟩ := hExistsBase2 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_evaluationTransfer S.W.M S.W.mass
  have hX := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))).1
  have hRNonneg2 : 0 ≤ R := (normOf_nonneg _).trans (hR.norm_le_of_boundedBy S.W.mass).1
  have hOneLeLamT : 1 ≤ s.lam * s.t := by nlinarith
  have hTCast : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := upperScaleNN s.etaOfScale s.lam • (S.T.G j E).truncate2 s.t.toNNReal
  have hEqvY : Invariant2 E y :=
    fixed_smul (fun g hg => by rw [smul_truncate, (S.T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hE.1 g hg]) _
  have ry : IsBoundedBy y (2 * s.lam * s.t) := by
    refine ((isBoundedBy_truncate _ _).smul _).mono ?_
    rw [hTCast]
    exact mul_le_mul_of_nonneg_right hHiCoe2 (by linarith)
  have hDistLe : dist y (upperScaleNN s.etaOfScale s.lam • S.T.G j E) ≤ s.invLambdaPow 17 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    have hG := S.T.G_norm_sq_and_gaussian_moments j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [hTCast]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, hTCast]
    nlinarith
  set w := yo B.X ⊞₂ y with hwInv
  have hBoxR : IsBoundedBy w (R + 2 * s.lam * s.t) := hR.box ry
  have hRadiusLe : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have hBoxAll : ∀ i : Fin (s.floorJPower C₀ + 1), IsBoundedBy (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (action_preserves_bounds_and_grid (δ := 0) _).1 hBoxR
  have hFunEq : (fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.floorJPower C₀ + 1) => yo (shift2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lift2 B.Y ω) ⊞₂ y := by
    funext i
    rw [hwInv, smul_box2, hShiftLift2.eqv _ _ hX, B.hRenameShift, hEqvY _ (hEProp _)]
  obtain ⟨ξ, hξ, hXiSpec⟩ := L.exists_strict_minimizer (hPoint13 p) hRadiusPos6 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ hBoxAll
  obtain ⟨err, e0, e1, e2⟩ := chain_of_normal S L (ϑ := s.exceptionRateNNReal 16) (r := r)
    (by rw [← NNReal.coe_pos, hLamEq]; exact hRadiusPos6)
    (hPoint13 p) (inv_nonneg.2 (by linarith)) hRadiusBound5 (by linarith)
    (by rw [hLamEq]; linarith) (fun i => B.g (i + 1)) hBoxR hzb (hLamEq ▸ hξ)
  refine ⟨L.evalAt 0 ξ, err, e0, e1, (L.evalAt_bounded_iff 0).2 hXiSpec, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [hFunEq] at hξ
    refine hStep23 p S.W S.T L j hj B.X B.Y E yo δ y ξ hShiftLift2 hX hE.1 hXE hEqvY hDistLe hwr (fun i => ?_) hξ
      (hXiSpec.mono hRadiusLe)
    dsimp only
    rw [← congrFun hFunEq i, norm2, ← action_zero (B.g (i + 1)), _root_.dist_smul, ← norm2]
    exact ⟨(hBoxAll i).mono hRadiusLe, by nlinarith [norm_box_le_add (yo B.X) y, (ry.norm_le_of_boundedBy S.W.mass).1]⟩
  · have d1 := dist_box_eq_of_compatible (yo B.X) (upperScaleNN s.etaOfScale s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_pushforward] at d1
    rw [hLamEq]
    linarith [dist_triangle anchor (S.shiftIncrement (yo B.X ⊞₂ upperScaleNN s.etaOfScale s.lam • S.T.G j E)) (S.shiftIncrement w),
      hControlledApprox E hE]

end AuxiliaryTheory.PrimeCoordinates
