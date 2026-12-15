/- Reading edition
Combines three-point approximation with a scaled index element and stabilizer projection
to obtain rational lifts with explicit radius, degree and norm bounds.
-/

module

public import P.PrimeCoordinates.T.ThreePointGenericFiberLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
open MetricCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem entropy_restriction_eq_log_sum : H (restrictTo B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have exists_uniform_multiplier_of_lifts := B.exists_uniform_multiplier_of_lifts h h'
  rw [← le_antisymm (entropy_le_of_determined_aux (coordinate_restriction_nondegenerate _).1 (B.pair_index_mutual_dependence h h').1) (entropy_le_of_determined_aux exists_uniform_multiplier_of_lifts.1 (B.pair_index_mutual_dependence h h').2), exists_uniform_multiplier_of_lifts.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
theorem cutBoxAtSix_eq_stabilizerProj (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : Invariant2 (pair2 B.X B.Y) z) : cutBoxAtSix θ B z =
    stabilizerProj (restrictTo B.I) (hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => B.g (sampleDegrees v) • z) 6 ⊞₂ θ • indexElement W B.I) := by
  have label : ∀ v, Invariant2 (restrictTo B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.pair_index_mutual_dependence h h').1).smul (B.g v)).mono fun ω ω' e => (B.reindex2 v).inv2.2 ω ω' e
  have fix : Invariant2 (restrictTo B.I) (hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => B.g (sampleDegrees v) • z) 6) := fun g hg => by
    rw [smul_eval_int (injective_cast_zero_two_three hp)]
    exact congrArg (hDataZ p _ · 6) (funext fun v => label _ g hg)
  rw [cutBoxAtSix, signed_tail_eq_indicator_sub (B := SignedDigitExpansion.copySupport B.I) (T := restrictTo B.I) rfl fix, SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport, one_smul]
end Shadow

theorem norm_stabilizerProj_le {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} (Z : SampleDomain → Γ) (u : W.M.F) :
    norm2 (stabilizerProj Z u) ≤ norm2 u := by
  have cc := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  have := (CompleteCATZeroSpace.lipschitz_proj cc).dist_le_mul u 0
  rwa [CompleteCATZeroSpace.proj_eq_self cc (stabilizer_fixed_closed_subcone Z).1.zero, NNReal.coe_one, one_mul] at this

theorem upperLevel_le_two_mul {s : Sc} (h : 0 ≤ s.lam) : (upperLevel s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.etaOfScale := sq_nonneg _
  rw [upperLevel, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

theorem exists_rat_indexed_cut_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CoordSlot) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (restrictTo I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm2 w ≤ ∑ v, norm2 (y v) + 2 * s.lam * √(H (restrictTo I)) + 8 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (sampleDegrees v : ℤ)) yb 6 ⊞₂
          θ • indexElement (A.res p.1) I) ≤ ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, hPosCase⟩ := exists_rat_threePoint_approx hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := exists_rat_approx_indexElement hA (c + 3)
  obtain ⟨C₃, box⟩ := exists_rat_approx_add_reduction hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [hPosCase, neg, box, eventually_le_lambda 18, eventually_mul_log_pow_le_lambda 1 2, eventually_mul_lambda_pow_le_J 2 m, eventually_le_J 2, eventually_lambda_power_absorption 2 1 (c + 1), eventually_lambda_power_absorption 2 0 c,
    eventually_invPowers_pos_antitone] with s hPosCase neg box hl hTLeL hm hIndexJ hLeftEstimate hRightEstimate ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hInvLambdaPowLeOne : ∀ a, s.invLambdaPow a ≤ 1 := fun a => by simpa [Sc.invLambdaPow] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have hFourJLeCube : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hIndexJ hIndexJ (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRatioHeight, hRatioBound⟩ := hPosCase y R D hy (hR.trans (hLamPowMono (by omega))) hD
  obtain ⟨n₀, hIndexSpec, hIndexBound⟩ := neg I hI
  have hSmulIsRat : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hIndexSpec.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hSmulDistLeOne : dist (θ • n₀) (θ • indexElement A.toEquivariantModel I) ≤ 1 := by
    rw [MetricCone.dist_smul_smul]
    rw [pow_one] at hLeftEstimate
    exact le_trans (by gcongr) (hLeftEstimate.trans (hInvLambdaPowLeOne _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨hLamPowMono (by omega), hLamPowMono (by omega), by positivity⟩
  obtain ⟨w, hwSpec, hwApprox, hwBound⟩ := box h (θ • n₀) _ _ _ _ rat hSmulIsRat
    (by linarith [step c, hLamPowMono (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, hLamPowMono (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, hwSpec.mono (by linarith) (by linarith [step m]), ?_, (hRatioBound.conj2 hwBound).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have hIndexNormEq : norm2 (indexElement A.toEquivariantModel I) = √(H (restrictTo I)) := by
      rw [← (indexElement_moments_and_norm_sq (W := A.toEquivariantModel) I).2, Real.sqrt_sq (normOf_nonneg _)]
    have hSmulNormBound : norm2 (θ • indexElement A.toEquivariantModel I) ≤ 2 * s.lam * √(H (restrictTo I)) := by
      rw [normOf_smul, hIndexNormEq]
      gcongr
    have := dist_box_eq_of_compatible h (θ • n₀) 0 0
    rw [box_zero] at this
    unfold norm2 at hRatioHeight hSmulNormBound ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • indexElement A.toEquivariantModel I) 0, hInvLambdaPowLeOne (c + 3)]
  · rw [pow_zero, mul_one] at hRightEstimate
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (lipschitz_reduce p.1 _ _).trans hSmulDistLeOne
    rw [ArithmeticModel.reduce_smul p.1 θ (indexElement _ I), reduce_indexElement] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hInvLambdaPowLeOne (c + 3)]

end AuxiliaryTheory.PrimeCoordinates.Lift
