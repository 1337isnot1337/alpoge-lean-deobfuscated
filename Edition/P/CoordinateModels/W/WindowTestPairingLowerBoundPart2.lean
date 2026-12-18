/- Reading edition
Combines window-weight Gram identities with limit test hypotheses to prove lower bounds on
pairings with finite slope sums, first for single windows and then for open subsets of the
admissible interval.
-/

module
public import P.CoordinateModels.Z.ZilberPinkWeightedGramIdentities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TensorConstruction
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {X Y : SampleDomain → ZMod (p ^ (m + 1))}
  (hE : Uniform2 (pair2 X Y))
include hE

theorem projective_constructions_congr {x x' y y' : LevelFunction W (m + 1)} (hx : ∀ E, Uniform2 E → x E = x' E)
    (hy : ∀ E, Uniform2 E → y E = y' E) : middleShiftedTriple x y X Y = middleShiftedTriple x' y' X Y ∧
      firstShiftedTriple x y X Y = firstShiftedTriple x' y' X Y ∧ ∀ s, finiteSlopeSum x y X Y s = finiteSlopeSum x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := nondegenerate_pair_iff.1 hE
  simp [middleShiftedTriple, firstShiftedTriple, finiteSlopeSum, hx X hX, hx Y hY, hx _ (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hE)).1, hy Y hY,
    fun c => hx _ (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_shear2 hE c)).1]

variable [W.IsDense] (S : Scheme2 D) {η l : ℝ}

theorem window_limits_eq_and_fiber_dist_le (h : PrimeCoordinates.WindowParameterBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) :
    projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y) = projectiveLimit p (threePoints p) (subspaceLiftSum S (schemeTensor η l) X Y) ∧
      ∀ s : ZMod p, dist (supportFiberLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y) (embed2 p s))
        (gradedFiniteSlopeSum S (schemeTensor η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * dyadicScale η := by
  obtain ⟨L⟩ := exists_lp_isometry_of_opposite_pairs (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (hRenamed : Uniform2 E) =>
    (S.generator_smul_weight (isWindowWeight_windowIndicator hI) (lo η l).toNNReal hj hRenamed).trans
    (congrArg _ (S.link η l h hI L j _ (hRenamed.comp (balanced_reduce hj))))
  obtain ⟨a, b, c⟩ := projective_constructions_congr hE (fun E hRenamed => (G _ le_rfl E hRenamed).trans (by
    rw [show reduce2 p (m + 1) ∘ E = E from funext fun _ => reduce_self _])) (G m m.le_succ)
  simpa only [weightedProjectiveTriple, subspaceLiftSum, gradedFiniteSlopeSum, a, b, c] using shifted_triples_of_nondegenerate_pair h L m hE

variable {ξ : FrobeniusProjectiveFiltration p W.M} (s : ZMod p)

theorem gram_window_lower_bound_of_test (h : PrimeCoordinates.WindowParameterBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) {t : ℝ} (ht : 0 < t)
    (hOneLeT4 : t ≤ 1) (hη : η ≤ t ^ 2) (test : norm2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ^ 2 ≤
      pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ξ) :
    (8 * m + 5 - (12 * norm2 ξ + 8) * t) * logInner p (schemeTensor η l) (schemeTensor η l) ≤
      pairing2 (ξ.eval2 (embed2 p s)) (gradedFiniteSlopeSum S (schemeTensor η l) X Y s) := by
  have n := (window_limits_eq_and_fiber_dist_le hE S h hI).2 s
  have e := window_errors_le_weightPairing h ht hOneLeT4 hη
  have k := gram_lower_bound_of_dist_le (u := ξ.eval2 (embed2 p s)) (by
    rw [← generic_fiber_projective_limit, LocalModels.ProjectiveFiltration.normFromZero_genericFiber]; exact test.trans (LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [LocalModels.ProjectiveFiltration.normFromZero_genericFiber, norm_weightedSlopeSum_sq S hE ((isWindowWeight_windowIndicator hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (normOf_nonneg ξ), e.2]

theorem gram_open_lower_bound_of_tests {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ admissibleWindow p)
    (test : ∀ η l, PrimeCoordinates.WindowParameterBounds p η l → joinShiftedUnit η l ⊆ U → norm2 (projectiveLimit p (threePoints p)
      (weightedProjectiveTriple S (schemeTensor η l) X Y)) ^ 2 ≤ pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ξ) :
    (8 * m + 5) * logInner p (indicatorWeight U) (indicatorWeight U) ≤ pairing2 (ξ.eval2 (embed2 p s)) (gradedFiniteSlopeSum S (indicatorWeight U) X Y s) := by
  have hMeasurableAux := isWindowWeight_identityIndicator hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * norm2 ξ + 8 := by linarith [normOf_nonneg ξ]
  rw [← norm_weightedSlopeSum_sq S hE hMeasurableAux s]
  refine norm_sq_le_gram_of_approx (12 * norm2 ξ + 8) fun t ht hOneLeT4 => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := exists_routing_approx S.hScaledBound8 hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, isWindowWeight p (schemeTensor η l) := fun l hl => (isWindowWeight_windowIndicator (hI' l hl)).smul _
  refine ⟨gradedFiniteSlopeSum S (∑ l ∈ Λ, schemeTensor η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, dist_weightedSlopeSum_sq S hE hMeasurableAux (isWindowWeight.sum2 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [norm_weightedSlopeSum_sq S hE (isWindowWeight.sum2 pf), weightPairing_window_sum_self hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => gram_window_lower_bound_of_test hE S s (hΛ.par l hl) (hI' l hl) ht hOneLeT4
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (sum_gram_le_gram_weightedSlopeSum S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, logInner p (schemeTensor η l) (schemeTensor η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end AuxiliaryTheory.CoordinateModels.TensorConstruction
