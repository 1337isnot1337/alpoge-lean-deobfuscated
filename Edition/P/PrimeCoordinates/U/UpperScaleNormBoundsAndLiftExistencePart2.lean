/- Reading edition
Bounds norms of scaled partition elements and tower generators by multiples of the scale
product. It combines these estimates to produce an approximating family that controls
projected sums within a fixed multiple of the error.
-/

module

public import P.PrimeCoordinates.H.HighLowApproximationBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

theorem fixed_proj_eq_of_equivariant {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ]
    {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E') :
    fixedProj (x E) = fixedProj (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hRenamed.1 (same_law_of_nondegenerate hE hRenamed)
  subst hg
  rw [← hx g E hE]
  exact ((fixed_proj_invariant_and_fixed g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : ParameterSet s n C₀ p) {T : TowerConstants2 W n s.lam s.etaOfScale} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem norm_level_partition_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : norm2 (s.lambdaNNReal • partitionValue W E) ≤ s.lam * s.t := by
  have sq := normFromZero_partitionElement_sq (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [normOf_smul, h.coe_level_param]
  nlinarith [normOf_nonneg (partitionValue W E), h.t_lower_bound, h.hLogLeSq, h.eventually_lam_pos]

include hj
omit [W.IsDense] in
theorem norm_scaled_G_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    norm2 (upperScaleNN s.etaOfScale s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : norm2 (T.G j E) ≤ s.t := by
    nlinarith [(T.G_norm_sq_and_gaussian_moments j hj.le E hE).1, normOf_nonneg (T.G j E), h.scaled_linear_term_le_fourth_pow, h.t_lower_bound,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.variance_le_two]
  rw [normOf_smul]
  exact mul_le_mul h.upper_scale_bounds.2 this (normOf_nonneg _) (by linarith [h.eventually_lam_pos])

omit [W.IsDense] in
theorem norm_tower_q_le {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : norm2 (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.q_norm_le j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.eventually_lam_pos]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.scaled_linear_term_le_fourth_pow, h.t_lower_bound]⟩

theorem residue_zero_iff_exists_nsmul {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (SampleDomain → ZMod q) → W.M.F} {X : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hS : TaggedSlotIndex T j δ yo)
    (hP : TowerShiftBounds T j δ (2 * q') yo) (hu : Uniform2 (pair2 X X')) {E₀ : SampleDomain → ZMod (p ^ n)}
    (hNondegEZero : Uniform2 E₀) (hEZeroIndep : prob (fun ω => E₀ ω ≠ project2 _ (lift2 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hWitness : norm2 (fixedProj (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X'))))) ≤ δ) :
    ∃ yh, TowerSandwichBounds T j (5 * ε) yh ∧
      ∀ E, PrimePowerApproximation s E (lift2 X') →
        dist (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨hNondeg, -, iX⟩ := nondegenerate_pair_iff.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have hDeltaLe : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.eventually_lam_pos.le (by linarith [h.t_lower_bound])
  have hLamMulLe : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have hAvgFour := h.exists_rounded_average 4
  have hAvgThree := h.exists_rounded_average 3
  set y := stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))
  set yh := (projectedShift s.lambdaNNReal ρ yo : (SampleDomain → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := projected_shift_equivariant2 s.lambdaNNReal ρ hS.eqv
  have up := projected_shift_approx_le_partition hj hS.eqv hP (by linarith) s.lambdaNNReal ρ
  obtain ⟨A, hA, iA, hCouplingErrorLe⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) (lift2 X')) iX.symm (by prove_determined_by) hNondegEZero
  have hTrans := hCouplingErrorLe.trans hEZeroIndep
  have hDistY : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    dist_proj_to_projected_shift_le hj h hS hq hP (by linarith [h.prime_pow_le_succ]) (by linarith) hNondeg hA iA.symm
      (hTrans.trans (by linarith))
  have hν : ∀ E, Uniform2 E → norm2 (fixedProj (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [fixed_proj_eq_of_equivariant eqv hE hA]
    have := (norm_global_proj_le_add_dist _ _).trans (add_le_add hWitness ((dist_comm _ _).trans_le hDistY))
    linarith
  have lo := low hj h hS hPowLe23 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hRenamed => by
    have := mul_le_mul_of_nonneg_left (norm_tower_q_le (T := T) h hj hE) ρ.coe_nonneg
    have := norm_level_partition_le (W := W) h hRenamed
    refine (norm_box_le_add _ _).trans ?_
    rw [normOf_smul]; linarith) hν
  have hc : s.lam ≤ ((ρ * upperScaleNN s.etaOfScale s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.upper_scale_bounds.1, h.eventually_lam_pos]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using projected_shift_line_dist_le hj hS.eqv hP (by linarith) s.lambdaNNReal ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hRenamed => by
      have := mul_le_mul_of_nonneg_left (norm_scaled_G_le (T := T) h hj hRenamed) ρ.coe_nonneg
      have : norm2 (s.lam.toNNReal • partitionValue W E) ≤ s.lam * s.t := norm_level_partition_le h hE
      refine (norm_box_le_add _ _).trans ?_
      rw [mul_smul, normOf_smul ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have hMismatch : prob (fun ω => A ω ≠ E ω) ≤ _ := event_measure_le_add_of_imp_or hTrans hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have hResult := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J eqv up hA hE.1 (hMismatch.trans (by linarith))
  have := h.four_mul_scale_bound_le_one (ϱ := s.lambdaNNReal) (by rw [h.coe_level_param]; linarith [h.eventually_lam_pos])
  linarith [dist_triangle y (yh A) (yh E)]

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
