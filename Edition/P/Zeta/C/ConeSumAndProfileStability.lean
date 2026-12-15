/- Reading edition
Shows that finite box sums of cone evaluations collapse to a product index and bounds the
distance between scaled evaluations of pointwise close decreasing profile families.
-/

module
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.P.ProfileDistanceBoundAndFunctionalNonneg
public import P.ZeroEstimates.W.WeightedInnerProductEstimates
public import P.ZeroEstimates.T.TwoProfileShearsAndAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

section JetIndex

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem binomial_matrix_zero {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomialMatrix (0 : R) Z = Z := by
  have h1 : pascalShiftMatrix r (0 : R) = 1 := by
    ext i l
    simp only [pascalShiftMatrix, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [binomialMatrix, h1]

theorem finset_box_sum_cone_eq_prod (S : Scheme2 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → ProfileFamily r)
    (hb : ∀ φ i, IsDecreasingProfile n (b φ i)) {E : SampleDomain → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) :
    (coneSum Finset.univ fun φ => Cone.coneSum2 S n (b φ) fun o l => E o (φ, l)) =
      Cone.coneSum2 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, hFlatCone, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), layeredDigitSum S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hb q.1 q.2))
  rw [Cone.coneSum2, hFlatCone.finsetBoxSum_prod hu]
  rfl

end JetIndex

theorem dist_smul_eval_le_of_close {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → ProfileFamily m) (ha : ∀ φ, IsDecreasingTable n (a φ)) (hb : ∀ φ, IsDecreasingTable n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : SampleDomain → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    dist (c • GradedFlag.nodeFrameSum (w := w) P n a E (some 0)) (GradedFlag.nodeFrameSum (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [GradedFlag.nodeFrameSum, dif_neg h7, MetricCone.smul_zero2, dist_self]
    exact Real.sqrt_nonneg _
  simp only [GradedFlag.nodeFrameSum, dif_pos h7, nodeShellPoint, finiteShellPoint, Int.cast_zero, binomial_matrix_zero]
  rw [finset_box_sum_cone_eq_prod _ a (fun φ => ha φ) hE, finset_box_sum_cone_eq_prod _ b (fun φ => hb φ) hE,
    ← Cone.cone_sum_smul _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), IsDecreasingProfile n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => NumberFieldResults.isDecreasingProfile_smul5 (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.dist_sq_cone_sum_eq_block_sum _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.SaturatedFiltration.subspace_dist_sq_le_uniform_error (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [IntegralEstimates.measureReal_univ_eq_log] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end ZetaTheory.SieveParams.RampTable
