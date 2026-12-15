/- Reading edition
Constructs renaming-invariant approximants independent of a box variable, bounds
disagreement probabilities by a union bound, and gives distance estimates for tower
constants and truncations eventually along the scale filter.
-/

module

public import P.AuxiliaryBounds.S.ShiftCombinationInvariance
public import P.AuxiliaryBounds.A.AsymptoticScaleInequalities
public import P.AuxiliaryBounds.G.GoodApproximationTransferLemmas
import P.PrimeCoordinates.E.EvaluationTransferFromApproximableFamilies

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (pair_dependsOn_support)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Loc
export _root_.AuxiliaryTheory.PrimeCoordinates.Loc (of_determined)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Loc
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
export _root_.AuxiliaryTheory.PrimeCoordinates.TowerApproximation (abs_integerLift_le_modulus fst_factors_through_pair indep_of_determined_right)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IsDiscreteBounded eventually_lambda_power_absorption nonempty_evaluationTransfer exists_independent_fresh_realization genericFiberPoint evaluation_transfer_map_bound)
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_sample_error_bound map_preserves_bounds_and_grid)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
export _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure (restrict_dependsOn norm_box_le_add)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section PrimePowerApproximation
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_indep_fixed_approximation {s : Sc} (B : Box q q') {E₀ : SampleDomain → ZMod m} (h₀ : PrimePowerApproximation s E₀ (lift2 B.Y)) :
    ∃ E : SampleDomain → ZMod m, PrimePowerApproximation s E (lift2 B.Y) ∧ Indep B.X (pair2 B.Y E) ∧ ∀ v, rename2 (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := exists_independent_fresh_realization (Z := fun _ => ()) (V := project2 m (lift2 B.Y))
    (Loc.of_determined (Z := B.Y) ⟨_, coord_dependsOn_singleton _ _⟩ fun ω ω' h => by simp [project2, lift2, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [prob]⟩ B.I
  have hF : determinedBy E (pair2 B.Y (restrictTo U)) := fun ω ω' h => hf ω ω' (by simp_all [project2, lift2, Prod.ext_iff])
  have hDisjoint : Disjoint {digitIndex q B.firstIndex} ({digitIndex q' B.secondIndex} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, TowerApproximation.indep_of_determined_right (indep_of_disjoint_supports (coord_dependsOn_singleton _ _)
    (Locality.pair_dependsOn_support (coord_dependsOn_singleton _ _) (restrict_dependsOn U)) hDisjoint)
    (pair_determinedBy_restrict_union (TowerApproximation.fst_factors_through_pair _ _) hF), fun v => EquivariantPartitions.rename_eq_of_factors_through ?_ hF⟩
  show pair2 (rename2 (B.g v) B.Y) (rename2 (B.g v) (restrictTo U)) = _
  rw [B.rename_invariant, Renaming.rename_eq_of_disjoint (B.reindex2 v) hd (restrict_dependsOn U)]

theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : prob A ≤ prob B + prob C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem shift_disagreement_le_error_add_ratio {X : SampleDomain → ZMod q} {Y : SampleDomain → ZMod q'} {E : SampleDomain → ZMod m} (hX : Uniform2 X)
    (hi : Indep X Y) (v : ℕ) :
    prob (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((shift2 X (fun ω => v * lift2 Y ω) ω).val : ZMod m)) ≤
      prob (fun ω => E ω ≠ project2 m (lift2 Y) ω) + v * q' / q := by
  refine (event_measure_le_add_of_imp_or fun ω h => ?_).trans (add_le_add le_rfl
    (shift_wraparound_prob_le (V := fun ω => (v : ℤ) * lift2 Y ω) hX (TowerApproximation.indep_of_determined_right hi fun ω ω' h => by
      simp [lift2, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [lift2, project2] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (TowerApproximation.abs_integerLift_le_modulus Y ω) (Nat.cast_nonneg v)

end PrimePowerApproximation

theorem eventually_exists_box_shift_approximation (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.basePowAddTwo n C₀ (k + 1)) (s.basePowAddTwo n C₀ k), ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n),
      PrimePowerApproximation s E (lift2 B.Y) ∧ Indep B.X (pair2 B.Y E) ∧ (∀ v, rename2 (B.g v) E = E) ∧ ∀ v ≤ s.floorJPowTriple C₀ + 1,
      prob (fun ω => upper_companion p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        upper_companion p.1 n (shift2 B.X (fun ω => v * lift2 B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_integerLift_sizeParams n (C₀ := C₀) (by omega), SizeParams.hat, eventually_scaled_budget_ratio_le n h₀, eventually_le_J 2]
    with s hConstantCase2 hExistsBase2 hw hIndexJ p k hk B
  have : ∀ k, NeZero (s.basePowAddTwo n C₀ k) := fun k => ⟨by have := s.two_le_base_pow_add_two n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_base_pow_add_two ..) (s.two_le_base_pow_add_two ..))
  obtain ⟨E₀, hE0Spec⟩ := hExistsBase2 (hConstantCase2 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := exists_indep_fixed_approximation B hE0Spec
  refine ⟨E, hE, hi, hg, fun v hvMem => (shift_disagreement_le_error_add_ratio hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hIndexJ)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hvMem)
    (Nat.cast_nonneg (s.basePowAddTwo n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem eventually_dist_q_le_one_of_disagreement (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ L L', Uniform2 L → Uniform2 L' →
    prob (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_entropy_error_le 1, eventually_log_pow_le_J n C₀, eventually_dyadic_and_upper_scale_bounds, eventually_le_J 2, eventually_le_lambda 8]
    with s hf hLogBound28 hw hIndexJ hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hIndexJ)
  have hd := dist_le_of_disagreement_bound (T.equivariantQ j hj).eqv (ϱ := hiNNReal s.etaOfScale s.lam)
    (fun E E' hE => by rw [T.leScaled j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (hLogBound28 p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.invLambdaPow, pow_one] at hd hR h1 ⊢
  nlinarith

theorem eventually_shifted_combination_truncation_le (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, Uniform2 (pair2 E₁ E₂) →
    dist (shiftedCombination T j E₁ E₂ c) ((shiftedCombination T j E₁ E₂ c).truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [eventually_dist_truncate_le_rate 17, eventually_dyadic_and_upper_scale_bounds, eventually_le_log (1600 * ((n : ℝ) + 1)), eventually_le_lambda 0, eventually_le_log 0]
    with s hc hw hWeight18 hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair h c)
  have hNormLeSqrt : norm2 (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (normOf_nonneg _) (by positivity)).2 (by
    rw [(T.norm_sq_spec j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : norm2 (shiftedCombination T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (norm_box_le_add _ _).trans (by
    rw [normOf_smul]
    nlinarith [T.hNormBound38 j hj _ hE.1, mul_le_mul hw.2 hNormLeSqrt (normOf_nonneg _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.gaussian_sum j hj _ _ (nondegenerate_line_point_pair h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem eventually_scaled_gaussian_truncation_le : ∀ᶠ s : Sc in scaleFilter, ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0), HasGaussianMoments x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * norm2 x ^ 2 ≤ a ^ 2 → hiNNReal s.etaOfScale s.lam * dist x (x.truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [eventually_dist_truncate_le_rate 19, eventually_dyadic_and_upper_scale_bounds, eventually_lambda_power_absorption 2 1 17, eventually_le_log 0, eventually_le_lambda 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := normOf_nonneg x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (hiNNReal s.etaOfScale s.lam : ℝ) * dist x (x.truncate2 a) ≤ 2 * s.lam * s.invLambdaPow 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.invLambdaPow 17 := by simpa using hti

theorem chain_of_normal {p : ℕ} [Fact p.Prime] [NeZero p] {ambient : ResidueClosureModel p} {n : ℕ} {lam η : ℝ}
    (S : DenseTowerRealization ambient n lam η) (L : EvaluationTransfer S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → RenamingGroup)
    {w : S.W.M.F} (hw : IsBoundedBy w R) {centerPoint2 : ambient.M.F} (hz : IsDiscreteBounded centerPoint2 ϑ (r * ϑ)) {ξ : Filtration2 L.S}
    (hξ : L.IsStrictMinimizer ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (genericFiberPoint ambient.mass ν ϑ r (fun i => g i • centerPoint2) σ 0) (S.shiftIncrement (L.evalAt 0 ξ)) ≤
        √(err σ) + dist centerPoint2 (S.shiftIncrement w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_evaluationTransfer ambient.M ambient.mass
  have hThetaPos : (0 : ℝ) < ϑ := hTheta13
  have hRLeCube : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have hTwoRPiLe : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hRLeCube hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left hTwoRPiLe hThetaPos.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have hSmulCondition : ∀ i, IsDiscreteBounded (g i • centerPoint2) ϑ (r * ϑ) := fun i => (action_preserves_bounds_and_grid (g i)).2 hz
  have hwr : ∀ i, IsBoundedBy (g i • w) R := fun i => (action_preserves_bounds_and_grid (g i) (δ := 0)).1 hw
  obtain ⟨minimizerA, ha, -⟩ := L'.exists_strict_minimizer hν hThetaPos (by positivity) h2 _ fun i => (hSmulCondition i).2
  obtain ⟨minimizerB, hb, -⟩ := L'.exists_strict_minimizer hν hThetaPos hR h2' (fun i => FiniteRankModel.mapFiltration S.φ S.size2 (g i • w))
    fun i => (map_preserves_bounds_and_grid _ S.size2 (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, hErrBound, hErrAux⟩ := exists_sample_error_bound ambient.mass L' hTheta13 hν hπ hSmulCondition ha
  refine ⟨err, e0, hErrBound, fun σ hσ => (dist_triangle4 _ (L'.evalAt 0 minimizerA) (L'.evalAt 0 minimizerB) _).trans ?_⟩
  have d2 : dist (L'.evalAt 0 minimizerA) (L'.evalAt 0 minimizerB) ≤ dist centerPoint2 (S.shiftIncrement w) :=
    (L'.dist_evalAt_le 0 minimizerA minimizerB).trans <| (ha.distBound2 hb).trans_eq <| by
      simp only [S.shift_increment_renaming_smul2, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.evalAt 0 minimizerB) (S.shiftIncrement (L.evalAt 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (evaluation_transfer_map_bound S.W.mass ambient.mass S.φ S.size2 L L' hTheta13 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (hErrAux σ hσ 0))]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
