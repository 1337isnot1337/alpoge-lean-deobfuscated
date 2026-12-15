/- Reading edition
Records coercion identities and smallness facts for imported chain scale constants, norm
triangle inequalities, and an eventual rational approximation step whose prime reductions
stay close to a scaled shifted target.
-/

module

public import P.AuxiliaryBounds.B.BoxLiftApproximationPredicates
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescentPart2
import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedChain
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedChain (ScaleBounds3 eventually_scale_bounds eventually_log_pow_add_two_bound nondegenerate_coord2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedChain
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (DegreeEstimates exists_rat_approx_partitionElement exists_rat_approx_add_reduction reduce_partitionElement lipschitz_reduce)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (etaOfScale invLambdaPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedChain
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

namespace ScaleBounds3
open _root_.AuxiliaryTheory.PrimeCoordinates.ImportedChain.ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
theorem lambdaNNReal : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lam_pos.le

theorem rho2 (r : ℕ) : (s.rho2 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.t_pos.le r)

theorem eta_pos_and_le_one : 0 < s.etaOfScale ∧ s.etaOfScale ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.etaOfScale; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem upper_scale_nn_le_two_mul_lam2 : (hiNNReal s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  rw [hiNNReal, Real.coe_toNNReal', hi2]
  exact max_le (by nlinarith [h.eta_pos_and_le_one, h.eventually_lam_pos]) (by linarith [h.eventually_lam_pos])

theorem dyadic_scale_le_eta : logWindowWidth s.etaOfScale ≤ s.etaOfScale := by
  obtain ⟨h0, h1⟩ := h.eta_pos_and_le_one
  have hd : 0 < 1 - s.etaOfScale / 4 := by linarith
  rw [logWindowWidth]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end ScaleBounds3

def Small2 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_small_base_pow_add_two (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in scaleFilter, ∀ k ≤ 2 * n + 51, Small2 s (s.basePowAddTwo n C₀ k) :=
  (eventually_log_pow_add_two_bound n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem ex_succ_le_two_mul_add (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem one_le_ex (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem base_pow_add_two_mono {s : Sc} (h : 1 ≤ s.base_proof n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.basePowAddTwo n C₀ k ≤ s.basePowAddTwo n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem eventually_size_params_integer_lift_coord (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k l, 1 ≤ k →
    SizeParams s n C₀ (lift2 (coord2 (s.basePowAddTwo n C₀ k) l)) := by
  filter_upwards [eventually_integerLift_sizeParams n (C₀ := C₀) (by omega)] with s eventually_sizeParams_of_large_radius k l hk
  exact eventually_sizeParams_of_large_radius _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (nondegenerate_coord2 (Nat.le_add_left 2 _) l)

theorem eventually_exists_coord_prime_power_approx (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k l, 1 ≤ k → ∀ p : PowerOfTwoConstraints C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E (lift2 (coord2 (s.basePowAddTwo n C₀ k) l)) := by
  filter_upwards [eventually_size_params_integer_lift_coord n h₀, SizeParams.hat] with s eventually_sizeParams_of_large_radius hat k l hk p using hat (eventually_sizeParams_of_large_radius k l hk) p

theorem eventually_norm_G_le_one (n : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (T.G j E) ≤ 1 := by
  filter_upwards [eventually_scale_bounds, eventually_le_log n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ logWindowWidth s.etaOfScale := by
    rw [logWindowWidth]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.eta_pos_and_le_one.2])]; linarith [h.eta_pos_and_le_one.1]
  have hη : (j : ℝ) * logWindowWidth s.etaOfScale ≤ 1 :=
    calc (j : ℝ) * logWindowWidth s.etaOfScale ≤ s.t * s.etaOfScale := by
          gcongr; exacts [h.t_pos.le, (Nat.cast_le.2 hj).trans hn, h.dyadic_scale_le_eta]
      _ = s.t⁻¹ := by rw [Sc.etaOfScale, ← Sc.t]; field_simp [h.t_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.norm_sq_spec j hj E hE).1, normOf_nonneg (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
omit [CompleteCATZeroSpace X] in
theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  rw [norm2, norm2, add_comm]; exact dist_triangle x y 0

theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  nlinarith [normOf_box_sq x y, abs_inner_le_norm_mul_norm x y, le_abs_self (pairing2 x y), normOf_nonneg (x ⊞₂ y),
    normOf_nonneg x, normOf_nonneg y]

variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
theorem fixed_proj {Γ : Type} (Z : SampleDomain → Γ) (u : X) : Invariant2 Z (stabilizerProj Z u) :=
  CompleteCATZeroSpace.proj_mem ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) u

theorem fixed_by_stabilizer_zero {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : X) :=
  fun g _ => action_zero g

end Cone

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem exists_rat_lift_add_scaled_partition (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q)
    (u : A.M.F) (R D : ℝ), Uniform2 W → Small2 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      norm2 v ≤ norm2 u + s.lam * s.t / 20 + 2 ∧ ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J =>
        dist (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 2 := by
  obtain ⟨cF, hF0⟩ := exists_rat_approx_partitionElement hA 2
  obtain ⟨cB, hB0⟩ := exists_rat_approx_add_reduction hA h₀ (c + 3)
  refine ⟨cF + cB + 2, ?_⟩
  filter_upwards [hF0, hB0, eventually_scale_bounds, eventually_mul_lambda_pow_le_J 1 (cF + 1)] with s hF hB h hIndexJ q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.eventually_lam_pos
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold Small2 at hq; linarith
  obtain ⟨w, hw, hwBound⟩ := hF W hW.1 (by nlinarith)
  have hwScaled := hw.smul hA s.lambdaNNReal
  rw [h.lambdaNNReal, ← pow_succ'] at hwScaled
  have hLamInvPow : s.lam * s.invLambdaPow 2 = s.invLambdaPow 1 := by unfold Sc.invLambdaPow; field_simp
  have hNormLe : norm2 (partitionValue A.toEquivariantModel W) ≤ s.t / 20 := by
    nlinarith [normFromZero_partitionElement_sq (W := A.toEquivariantModel) hW.1, normOf_nonneg (partitionValue A.toEquivariantModel W), h.t_pos]
  obtain ⟨v, hWitness, hvBound, mv⟩ := hB u _ R _ D _ hu hwScaled (hR.trans (h.twice_pow_le (by omega)))
    (by nlinarith [h.hundred_mul_lam_mul_t_sq_le_lam_sq, h.twice_pow_le (show 2 ≤ c + 3 by omega)])
    (hD.trans h.J_le_cube) (by linarith [h.J_le_cube])
  have t1 := h.exceptionRate_le_one 1
  have hMono2 := h.exceptionRate_antitone (show 1 ≤ c + 3 by omega)
  refine ⟨v, hWitness.mono le_rfl ?_, ?_, mv.mono hMono2 fun p hp => ?_⟩
  · linarith [h.add_lam_pow_le_of_lt (show cF + 1 < cF + cB + 2 by omega) (show cB < cF + cB + 2 by omega)]
  · have e1 := norm_le_norm_add_dist v (u ⊞₂ s.lambdaNNReal • w)
    have e2 := norm_box_le_add u (s.lambdaNNReal • w)
    rw [normOf_smul, h.lambdaNNReal] at e2
    have hMulBound := mul_le_mul_of_nonneg_left
      ((norm_le_norm_add_dist w (partitionValue A.toEquivariantModel W)).trans (add_le_add hNormLe hwBound)) hl.le
    nlinarith
  · have hDistLe : dist (A.restrictValue p.1 (s.lambdaNNReal • w)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ s.invLambdaPow 1 := by
      rw [ArithmeticModel.reduce_smul, ← reduce_partitionElement p.1 hW.1, MetricCone.dist_smul_smul, h.lambdaNNReal, ← hLamInvPow]
      exact mul_le_mul_of_nonneg_left ((lipschitz_reduce _ _ _).trans hwBound) hl.le
    have e := dist_box_eq_of_compatible (A.restrictValue p.1 u) (A.restrictValue p.1 (s.lambdaNNReal • w)) (A.restrictValue p.1 u)
      (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ A.restrictValue p.1 (s.lambdaNNReal • w))
      (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W)]

theorem exists_rat_lift_scaled_stabilizer_proj (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s)
    {Γ : Type} (Z : SampleDomain → Γ) {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → Uniform2 W → Small2 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p =>
        dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj Z (s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo p)) + 3 := by
  obtain ⟨C1, hC1⟩ := exists_rat_lift_add_scaled_partition hA h₀ (k + 1)
  obtain ⟨projApprox, hApprox⟩ := exists_rat_stabilizer_proj_approximation (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + projApprox + 3, ?_⟩
  filter_upwards [hC1, hApprox, eventually_scale_bounds, eventually_mul_log_pow_le_lambda 100 r, eventually_mul_lambda_pow_le_J 1 (c + C1 + 2)]
    with s h1 h2 h hr hIndexJ 𝒮 Γ Z q _ W y yo hDataZ hW hq hy
  clear hC1 hApprox
  have hl := h.eventually_lam_pos
  have hρ := hy.smul hA (s.rho2 r)
  rw [h.rho2 r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.add_lam_pow_le_of_lt (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.one_le_lam_pow (c + 1)]
  obtain ⟨v, hWitness, -, mv⟩ := h1 W (s.rho2 r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.one_le_lam_pow (k + 1)]) (by linarith [h.one_le_lam_pow C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.twice_pow_le (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.hundred_mul_lam_mul_t_sq_le_lam_sq, h.twice_pow_le (show 2 ≤ k + 1 by omega), h.hundred_le_lam]
  obtain ⟨w, hw, -, hwBound2⟩ := h2 𝒮 Z v _ _ (fun p => s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) hDataZ hWitness
    (by linarith [h.one_le_lam_pow (k + 1)]) (by linarith [h.J_le_twice_sq, h.one_le_lam_pow C1])
  have hMono := h.exceptionRate_antitone (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.conj2 hwBound2).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.add_lam_pow_le_of_lt (show c + C1 + 2 < c + C1 + projApprox + 3 by omega)
      (show projApprox < c + C1 + projApprox + 3 by omega)]
  · rw [DenseTowerRealization.shift_increment_box, DenseTowerRealization.shift_increment_smul, DenseTowerRealization.shift_increment_smul, DenseTowerRealization.pushforward_partition_element (𝒮 p) hW.1] at hp
    have e := dist_box_eq_of_compatible (A.restrictValue p.1 (s.rho2 r • y)) (s.lambdaNNReal • partitionValue (A.res p.1) W)
      (s.rho2 r • (𝒮 p).shiftIncrement (yo p)) (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self, add_zero, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, h.rho2] at e
    rw [ArithmeticModel.reduce_smul] at hb
    linarith [dist_triangle (A.restrictValue p.1 v)
      (s.rho2 r • A.restrictValue p.1 y ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W)
      (s.rho2 r • (𝒮 p).shiftIncrement (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W), h.exceptionRate_le_one (k + 1)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedChain
