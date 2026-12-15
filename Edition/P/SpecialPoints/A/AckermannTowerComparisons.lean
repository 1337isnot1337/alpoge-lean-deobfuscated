/- Reading edition
Compares slot degrees and exponential towers with Ackermann iterates, proves monotonicity
of size bounds, and establishes closure of polynomial matrix-growth bounds under products,
sums, negation, transpose, scaling and adjoint maps.
-/

import P.SpecialPoints.E.ExplicitConstantSchedulesAndStatements
import P.PureShimura.P.PolynomialGrowthMatrixBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H
open PureShimura2 PureShimura2.H Setup6 Matrix
open Siegel2.uniformHeightOrSubspace (Control)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_add isLinearApproach_neg entryBound_transpose)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem slotDegree_le_ack (k x : ℕ) : GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, GrowthBounds.tower_succ2, pow_add]
    have h1 : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem towerE_le_A (k R : ℕ) : GrowthBounds.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [GrowthBounds.E_succ, A_succ_eq]
    refine (slotDegree_le_ack _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem ofE (h : ∃ c, c ≤ GrowthBounds.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (towerE_le_A j R), h.2⟩
theorem exists_le_mono (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem doubleCoverPoly {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem hzPrimeBound.up {D : Datum2} (h : hzPrimeBound D R) (e : R ≤ R') : hzPrimeBound D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.hundred_le_lam.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.hyPos.trans c, fun y m => (h.co y m).trans c, exists_le_mono h.us e⟩
theorem boundedThetaChartEquations_mono {D : Datum2} {C : D.ThetaFamilyData} (h : EffectiveResidueSeparation.boundedThetaChartEquations C R) (e : R ≤ R') : EffectiveResidueSeparation.boundedThetaChartEquations C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => height_bound_mono6 ((h.1 p m).2 ν) e⟩, h.2⟩
theorem BoundedInputData.up {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} (h : BoundedInputData R C ζ) (e : R ≤ R') : BoundedInputData R' C ζ :=
  ⟨h.hDist7.up e, h.seq2, ⟨h.matrixCentralizer.1.trans e, h.matrixCentralizer.2.1.trans e, height_bound_mono6 h.matrixCentralizer.2.2.1 e, boundedThetaChartEquations_mono h.matrixCentralizer.2.2.2 e⟩, exists_le_mono h.zero_add_shift_eq_mixed_add_zero e, exists_le_mono h.exists_scheme_bound_of_orthogonality e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def MainReduction3 (c : ℕ) (M : X → SquareMatrix n K) : Prop := ∀ x B, 2 ≤ B → w x B → Control (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → SquareMatrix n K}
theorem MainReduction3.of_dist_le2 (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → Control (a * B ^ c * |m x|) (M x)) : MainReduction3 w m (a + c) M :=
  fun x B b p => bound_mono8 (h x B b p) (mul_le_mul_of_nonneg_right (doubleCoverPoly le_rfl c B b) (abs_nonneg _))
theorem MainReduction3.up (h : MainReduction3 w m c M) (l : c ≤ c') : MainReduction3 w m c' M := fun x B b p => bound_mono8 (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem MainReduction3.mul19 (h : MainReduction3 w 1 c M) (h' : MainReduction3 w m c' M') : MainReduction3 w m (n + (c + c')) fun x => M x * M' x :=
  .of_dist_le2 n _ fun x B b p => bound_mono8 (coeff_degree_bound_mul (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem MainReduction3.r (h : MainReduction3 w m c M) (h' : MainReduction3 w 1 c' M') : MainReduction3 w m (n + (c + c')) fun x => M x * M' x :=
  .of_dist_le2 n _ fun x B b p => bound_mono8 (coeff_degree_bound_mul (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem MainReduction3.add (h : MainReduction3 w m c M) (k : MainReduction3 w m c' M') : MainReduction3 w m (2 + (c + c')) fun x => M x + M' x :=
  .of_dist_le2 2 _ fun x B b p => bound_mono8 (isLinearApproach_add (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem MainReduction3.neg2 (h : MainReduction3 w m c M) : MainReduction3 w m c fun x => -M x := fun x B b p => isLinearApproach_neg (h x B b p)
theorem MainReduction3.translateWitt (h : MainReduction3 w m c M) : MainReduction3 w m c fun x => (M x)ᵀ := fun x B b p => entryBound_transpose (h x B b p)
theorem MainReduction3.sub2 (h : MainReduction3 w m c M) (k : MainReduction3 w m c' M') : MainReduction3 w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.neg2
theorem MainReduction3.smul (r : K) (s : ‖r‖ ≤ a) (h : MainReduction3 w m c M) : MainReduction3 w m (a + c) fun x => r • M x := .of_dist_le2 a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem MainReduction3.const {C : SquareMatrix n K} (h : Control a C) : MainReduction3 w 1 (a + 0) fun _ => C := .of_dist_le2 a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem MainReduction3.one2 : MainReduction3 w 1 0 fun _ => (1 : SquareMatrix n K) := fun _ _ _ _ i j => by
  change ‖(1 : SquareMatrix n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem MainReduction3.coord3 (h : ∀ x B, w x B → Control B (M x)) : MainReduction3 w 1 1 M := fun x B _ p => bound_mono8 (h x B p) (by simp)
theorem MainReduction3.wt (h : ∀ x B, w x B → Control (m x) (M x)) : MainReduction3 w m 0 M :=
  fun x B _ p => bound_mono8 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem MainReduction3.adjoin_eq_ev {D : Datum2} (s : Setup6.SizeAtMost2 D R) {v : X → Vec2 D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    MainReduction3 w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .of_dist_le2 _ 1 fun x B b p i j => ?_
  rw [PureShimura2.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end PureShimuraBounds2.H
