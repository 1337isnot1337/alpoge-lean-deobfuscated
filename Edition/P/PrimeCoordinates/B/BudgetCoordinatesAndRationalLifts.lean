/- Reading edition
For 10 ≤ C₀ along scaleFilter, bounds budgets and tower norms and gives prime-power
approximations of integer lifts. Under DegreeEstimates, rational lifts approximate
scaled uniform partition box sums and stabilizer projections for most good primes.
-/

module

public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent
import P.Auxiliary.C.ConeGenerationAndReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

namespace ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
theorem lambdaNNReal : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem rho2 (r : ℕ) : (s.rho2 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.t_pos r).le
theorem scaleEta_pos_le_one : 0 < s.etaOfScale ∧ s.etaOfScale ≤ 1 := ⟨h.errorBound_pos 2, h.errorBound_antitone (Nat.zero_le 2)⟩
theorem upperScaleNN_le_two_mul : (upperScaleNN s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.scaleEta_pos_le_one
  have := h.lam_pos
  rw [upperScaleNN, upperWindow, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem dyadicScale_le_eta : windowLogWidth s.etaOfScale ≤ s.etaOfScale := by
  obtain ⟨h₀, h₁⟩ := h.scaleEta_pos_le_one
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end ScaleBounds3

def Small2 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_small_budget (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k ≤ 2 * n + 51, Small2 s (s.budget n C₀ k) :=
  eventually_log_pow_add_two_bound n (by omega) _
theorem ex_add_one_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem one_le_ex (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem budget_mono2 {s : Sc} (h : 1 ≤ s.baseSizeBound n C₀) {k k' : ℕ} (hk : k ≤ k') : s.budget n C₀ k ≤ s.budget n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
theorem eventually_sizeParams_integerLift (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k l, 1 ≤ k →
    HasUniformPrimePowerApproximations s n C₀ (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [eventually_lift_hasUniformPrimePowerApproximations n (C₀ := C₀) (by omega), eventually_one_le_scale_bound n (C₀ := C₀) (by omega)] with s hLiftSizeParams hb k l hk
  refine hLiftSizeParams _ _ (le_trans ?_ (budget_mono2 hb hk)) (nondegenerate_coord2 (s.two_le_budget n C₀ k) l)
  simp [Sc.budget]
theorem eventually_coord_primePowerApprox (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k l, 1 ≤ k → ∀ p : PrimeInDyadicInterval C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [eventually_sizeParams_integerLift n h₀, HasUniformPrimePowerApproximations.hat] with s hCoordSizeParams hat k l hk using hat (hCoordSizeParams k l hk)
theorem eventually_tower_norm_le_one (n : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (T.G j E) ≤ 1 := by
  filter_upwards [eventually_scale_bounds, eventually_log_power_absorption n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (normOf_nonneg _), (T.G_norm_sq_and_gaussian_moments j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * windowLogWidth s.etaOfScale ≤ j * s.invLogPow 2 := mul_le_mul_of_nonneg_left hs.dyadicScale_le_eta (Nat.cast_nonneg _)
    _ ≤ n * s.invLogPow 1 := mul_le_mul hj' (hs.errorBound_antitone one_le_two) (hs.errorBound_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.invLogPow] using hn

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
omit [CompleteCATZeroSpace X] in
theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by simpa [norm2] using dist_box_le_add_dist x y 0 0
variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
theorem fixed_proj {Γ : Type} (Z : SampleDomain → Γ) (u : X) : Invariant2 Z (stabilizerProj Z u) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 u).1
theorem fixedByStabilizer_zero {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : X) := fun g _ => action_zero g
end Cone

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem exists_rat_partition_sum_approx (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (u : A.M.F) (R D : ℝ),
    Uniform2 W → Small2 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ norm2 v ≤ norm2 u + s.lam * s.t / 20 + 2 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PrimeInDyadicInterval C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := exists_rat_approx_partitionElement hA 1
  obtain ⟨C₂, hAddReduction⟩ := exists_rat_approx_add_reduction hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [eventually_scale_bounds, hF, hAddReduction, eventually_mul_lambda_pow_le_J 1 (C₁ + 1)] with s hs hF hAddReduction hLamPowLeJ q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFSpec, hPartDist⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have hSmul := hFSpec.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hSmul
  have hl := hs.lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hWitness, hDistV, red⟩ := hAddReduction u _ _ _ _ _ hu hSmul (hR.trans (hs.lam_pow_mono (by omega)))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.lam_pow_mono (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hWitness.mono le_rfl ?_, ?_, red.mono (hs.exceptionRate_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.add_lam_pow_le_of_lt (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hPartNormLe : norm2 (partitionValue A.toEquivariantModel W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [normFromZero_partitionElement_sq hW.1]; linarith) (by positivity) |>.2
    have hSmulNormLe : norm2 (s.lambdaNNReal • F) ≤ s.lam * (s.t / 20 + s.invLambdaPow 1) := by
      rw [normOf_smul, hs.lambdaNNReal]
      gcongr
      linarith [norm_le_norm_add_dist F (partitionValue A.toEquivariantModel W)]
    linarith [norm_le_norm_add_dist v (u ⊞₂ s.lambdaNNReal • F), norm_box_le_add u (s.lambdaNNReal • F), hs.exceptionRate_le_one (c + 2), hs.lam_mul_exceptionRate_one]
  · have hReduceDist : dist (A.reduceFiltration p.1 (s.lambdaNNReal • F)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← reduce_partitionElement p.1 hW.1, ← hs.lam_mul_exceptionRate_one]
      gcongr
      exact (lipschitz_reduce p.1 _ _).trans hPartDist
    have := dist_box_le_add_dist (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lambdaNNReal • F)) (A.reduceFiltration p.1 u) (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lambdaNNReal • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W), hs.exceptionRate_le_one (c + 2)]

theorem exists_rat_stabilizerProj_approx (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ)
    {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → Uniform2 W → Small2 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward (stabilizerProj Z (s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yo p)) + 3 := by
  obtain ⟨C₁, hPartSumApprox⟩ := exists_rat_partition_sum_approx hA h₀ (k + 1)
  obtain ⟨C₂, hProjApprox⟩ := exists_rational_projection_approx (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [eventually_scale_bounds, hPartSumApprox, hProjApprox, eventually_mul_log_pow_le_lambda 4 r, eventually_mul_lambda_pow_le_J 1 (c + C₁ + 2)]
    with s hs hPartSumApprox hProjApprox hr hLamPowLeJ 𝒮 Γ Z q _ W y yo hLocZ hW hq hy
  have hySmul := hy.smul hA (s.rho2 r)
  rw [hs.rho2] at hySmul
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lam_pos m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.lam_pow_mono (show 2 ≤ k + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hLamPowLe : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.lam_pow_mono (show c + 1 ≤ c + C₁ + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_lam_pow (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.lam_pow_mono (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lam_pos (pow_pos hs.t_pos 2)
  obtain ⟨v, hWitness, -, hvBound⟩ := hPartSumApprox W _ _ _ hW hq hySmul (by linarith) (by linarith [hs.one_le_lam_pow C₁])
  obtain ⟨w, hw, -, hwBound⟩ := hProjApprox 𝒮 Z v _ _ (fun p => s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) hLocZ hWitness (by linarith)
    (by linarith [hs.J_le_twice_sq])
  refine ⟨w, hw.mono hrange ?_, (hvBound.conj2 hwBound).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hLamPowLe _).trans (hs.add_lam_pow_le_of_lt (by omega) (by omega))
  · linarith [hs.exceptionRate_antitone (show 1 ≤ k + 1 by omega)]
  · have := dist_box_le_add_dist (A.reduceFiltration p.1 (s.rho2 r • y)) (s.lambdaNNReal • partitionValue (A.res p.1) W) (s.rho2 r • (𝒮 p).pushforward (yo p))
      (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.rho2, ← ArithmeticModel.reduce_smul] at this
    have hCombEq : (𝒮 p).pushforward (s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) =
        s.rho2 r • (𝒮 p).pushforward (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W := by
      rw [TowerTransport.pushforward_add, TowerTransport.pushforward_smul, TowerTransport.pushforward_smul, TowerTransport.pushforward_partitionElement _ hW.1]
    have h₂ := hp.2
    rw [hCombEq] at h₂
    linarith [hp.1, hs.exceptionRate_le_one (k + 1), dist_triangle (A.reduceFiltration p.1 v)
      (A.reduceFiltration p.1 (s.rho2 r • y) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) (s.rho2 r • (𝒮 p).pushforward (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W)]

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
