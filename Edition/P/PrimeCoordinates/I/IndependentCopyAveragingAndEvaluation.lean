/- Reading edition
Controls height and evaluation errors of filtration averages and uses independent copies
to remove a perturbation from a minimization problem with explicit error bounds.
-/

module

public import P.PrimeCoordinates.E.EvaluationResidualAndHeightEstimates
public import P.PrimeCoordinates.R.RenamingOrbitsAndStabilizerProjections

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.IteratedContraction
open MetricCone

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} {L : EvaluationTransfer M hM} {u : ℕ → Filtration2 L.S} {R D : ℝ}

theorem zero_bounded_by_zero {S : Type*} [CompleteValuedLattice S] : IsBoundedBy (0 : Filtration2 S) 0 :=
  ⟨Filtration2.step_const_of_le neg_zero.le, fun _ ha => Filtration2.step_const_of_lt ha⟩

theorem eval_zero2 (L : EvaluationTransfer M hM) (s : K) : L.evalAt s 0 = 0 := by simpa using L.evalAt_smul s 0 0

theorem penalty_zero (L : EvaluationTransfer M hM) : L.totalDegree2 0 = 0 := by simpa using L.totalDegree_smul 0 0

theorem box_sum_radius_and_height_le (hR : 0 ≤ R) (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) (k : ℕ) :
    IsBoundedBy (boxSum u k) (k * R) ∧ L.totalDegree2 (boxSum u k) ≠ ∞ ∧ (L.totalDegree2 (boxSum u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [boxSum, penalty_zero] using zero_bounded_by_zero
  | succ k ih =>
    have hKMulRNonneg : 0 ≤ k * R := by positivity
    have dg := height_box_finite_and_subadditive (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [boxSum, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem rms_eval_box_sum_error_le (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (boxSum u k)) (boxSum (fun l => L.evalAt (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [boxSum, eval_zero2, rootMeanSquare]
  | succ k ih =>
    have hKSuccLeN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := box_sum_radius_and_height_le hR hu k
    have step := rms_eval_box_error_le (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.totalDegree2 (boxSum u k)).toReal + (L.totalDegree2 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((root_mean_square_mono (fun _ => dist_nonneg) fun i => ?_).trans (root_mean_square_add_le _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.evalAt (ν i) (boxSum u k) ⊞₂ L.evalAt (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [boxSum] using dist_box_eq_of_compatible (L.evalAt (ν i) (boxSum u k)) (L.evalAt (ν i) (u k))
      (boxSum (fun l => L.evalAt (ν i) (u l)) k) (L.evalAt (ν i) (u k))

theorem box_average_height_and_eval_error_le (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, IsBoundedBy (u l) R ∧ L.totalDegree2 (u l) ≠ ∞ ∧ (L.totalDegree2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.totalDegree2 (boxAverage u N) ≠ ∞ ∧ (L.totalDegree2 (boxAverage u N)).toReal ≤ D ∧
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (boxAverage u N)) (boxAverage (fun l => L.evalAt (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := box_sum_radius_and_height_le hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [boxAverage, L.totalDegree_smul, L.evalAt_smul, MetricCone.dist_smul_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [root_mean_square_mul_of_nonneg (by positivity), inv_mul_le_iff₀ hN']
  exact rms_eval_box_sum_error_le hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : EquivariantModel K}

theorem exists_lifted_group_action (L : EvaluationTransfer W.M W.mass) (g : RenamingGroup) : ∃ Ψ : Filtration2 L.S → Filtration2 L.S,
    (∀ ζ s, L.evalAt s (Ψ ζ) = g • L.evalAt s ζ) ∧ (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧ (∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : Filtration2 L.S), 0 ≤ ϑ →
      L.IsStrictMinimizer ν ϑ z ζ → L.IsStrictMinimizer ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.lifted_endomorphisms_compatible (W.act.hom g) (W.act.hom g⁻¹) (W.hActDim g) (W.hActDim g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : SampleDomain → Γ} {Z : SampleDomain → Δ}

omit [Infinite K] in
theorem independent_average_dist_sq_le {weightedWittMinor : ℕ → SampleDomain → Γ} {g : ℕ → RenamingGroup} (h : IndependentCopiesOver Z weightedWittMinor g) (hi : Indep (weightedWittMinor 0) Z) {x z : W.M.F}
    (hN : InFixedPolar x) (hx : Invariant2 (weightedWittMinor 0) x) (hz : Invariant2 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (boxAverage (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ norm2 (x ⊞₂ z) ^ 2 / N := by
  have fix : Invariant2 (pair2 Z (weightedWittMinor 0)) (x ⊞₂ z) :=
    fixed_box (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (independent_copy_average_limits h fix).1 N hN₀
  rwa [proj_box_eq_of_indep hi (fun _ _ e => e) hN hx hz, stabilizer_proj_eq_of_fixed2 hz] at mean

theorem le_ack_five_factorial_add [Fintype Γ] (L : EvaluationTransfer W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x indexedWittVariables z : ι → W.M.F} {ξ : Filtration2 L.S} (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hComparisonStep : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : Uniform2 E) (hi : Indep E Z) (hx : ∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ dist (indexedWittVariables i) (x i) ≤ τ) (hz : ∀ i, Invariant2 Z (z i))
    (hA : ∀ i, norm2 (indexedWittVariables i ⊞₂ z i) ≤ A) (h : L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ) (hξ : IsBoundedBy ξ R) {N : ℕ}
    (hN : 0 < N) (hKappa3 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.totalDegree2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.totalDegree2 ζ ≠ ∞ ∧
      L.penalizedEnergy ν ϑ z ζ ≤ L.penalizedEnergy ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨weightedWittMinor, g, rfl, hGSpec⟩ := exists_shift_sequence_of_indep hE hi
  choose Ψ ev dg range _ using fun l => exists_lifted_group_action L (g l)
  obtain ⟨fin, hMeasureLe, fib⟩ := box_average_height_and_eval_error_le (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have hShiftDistLeTau : ∀ i, dist (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i) ≤ τ := fun i =>
    (dist_box_eq_of_compatible _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have hAverageBound : importedHeightGapProof L ν z (boxAverage (fun l => Ψ l ξ) N) ≤ importedHeightGapProof L ν (fun i => indexedWittVariables i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (root_mean_square_le_with_error (add_nonneg hτ hKappa3) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : norm2 (x i ⊞₂ z i) ≤ A + τ := by linarith [norm_le_dist_add_norm (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i), hShiftDistLeTau i, hA i]
    have hAverageDistLeKappa : dist (boxAverage (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((independent_average_dist_sq_le hGSpec hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hKappa3).2
      gcongr
      exact normOf_nonneg _
    have hReduction7 : dist (boxAverage (fun l => g l • (x i ⊞₂ z i)) N) (boxAverage (fun l => L.evalAt (ν i) (Ψ l ξ)) N) ≤
        τ + dist (indexedWittVariables i ⊞₂ z i) (L.evalAt (ν i) ξ) := dist_box_average_le _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (indexedWittVariables i ⊞₂ z i) (L.evalAt (ν i) ξ), hShiftDistLeTau i]
    beta_reduce
    linarith [dist_triangle4_left (boxAverage (fun l => g l • (x i ⊞₂ z i)) N) (boxAverage (fun l => L.evalAt (ν i) (Ψ l ξ)) N) (z i)
      (L.evalAt (ν i) (boxAverage (fun l => Ψ l ξ) N)), dist_comm (L.evalAt (ν i) (boxAverage (fun l => Ψ l ξ) N))
      (boxAverage (fun l => L.evalAt (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (root_mean_square_nonneg _) hAverageBound 2
  have cross := mul_le_mul_of_nonneg_right (minimizer_residual_and_height_le h hComparisonStep hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have hScaledMeasureLe := mul_le_mul_of_nonneg_left hMeasureLe hComparisonStep
  rw [objective_eq_sq_div_two_add_penalty, objective_eq_sq_div_two_add_penalty]
  linarith

end AuxiliaryTheory.PrimeCoordinates.IteratedContraction
