/- Reading edition
Splits the weight at infinity into complementary profiles and combines an integrated
identity with three-point interpolation to bound the Gram pairing below by the profile
self-pairing.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Zeta.W.WeightedPairingIntegralIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.InterpolationGramLowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2 ZetaTheory.WeightedPairingDeterminantBound

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def linearInfinityProfile (m k : ℕ) (f : ℝ → ℕ) : ProfileFamily m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def shiftedPositivePartProfile (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : ProfileFamily m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def finitePointProfile (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : ProfileFamily m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem scaled_indicator_eq_finite_profile : (ϖ • weightedIndicatorTable (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = finitePointProfile m ϖ f := by
  funext i j μ
  simp only [finitePointProfile, weightedIndicatorTable, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold ZetaTheory.IsSaturated2.indicator2
  by_cases h : j < f μ <;> simp [h]

private theorem decreasing_rows_linear_infinity (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (linearInfinityProfile m k f) :=
  truncated_table_bounded_step hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := mem_window_of_pos hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem decreasing_rows_complement (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (shiftedPositivePartProfile m k ϖ f) :=
  truncated_table_bounded_step hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := mem_window_of_pos hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem decreasing_rows_finite_profile (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (finitePointProfile m ϖ f) :=
  truncated_table_bounded_step hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem linear_infinity_antitone_rows : isModuliDominated p (linearInfinityProfile m k f) := by
  intro i j μ _
  simp only [linearInfinityProfile, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem complement_antitone_rows : isModuliDominated p (shiftedPositivePartProfile m k ϖ f) := by
  intro i j μ _
  simp only [shiftedPositivePartProfile, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem linear_infinity_step_le (i : Fin m) (l : ℕ) (μ : ℝ) :
    linearInfinityProfile m k f i.castSucc l μ ≤ linearInfinityProfile m k f i.succ l μ + μ.toNNReal := by
  simp only [linearInfinityProfile, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem finite_profile_step_le (hf : AdmissibleBandProfile p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    finitePointProfile m ϖ f i.castSucc l μ ≤ finitePointProfile m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [finitePointProfile, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := mem_window_of_pos hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def projectivePointProfile (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : ProfileFamily m :=
  if v = OnePoint.infty then linearInfinityProfile m k f else finitePointProfile m ϖ f

open Classical in
private def infinityRemainder (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : ProfileFamily m :=
  if v = OnePoint.infty then shiftedPositivePartProfile m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : IntegralProjectivePoint :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem level_set_lift_eq (v : OnePoint (ZMod p)) : (lift p v).weightLevelSet p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, IntegralProjectivePoint.weightLevelSet]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem int_cast_neg_one_ne_neg_two : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem zero_fixed_by_finite_coord_stabilizer : FixedByFiniteCoordStabilizer (0 : W.M.F) := ⟨∅, AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _⟩

private theorem eval_zero_table {Z : SampleDomain → Fin (m + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (v : ℤ) :
    finiteShellPoint S n (0 : ProfileFamily m) Z v = 0 := by
  unfold finiteShellPoint
  have h0 : (0 : ProfileFamily m) = (0 : ℝ≥0) • (0 : ProfileFamily m) := (_root_.zero_smul ℝ≥0 (0 : ProfileFamily m)).symm
  rw [h0, ZeroEstimates.Cone.cone_sum_smul S (fun _ => zero_is_admissible _) 0 (ZetaTheory.ProjectiveLineShells.Rational2.nondegenerate_binomialMatrix_map hDataZ _), MetricCone.zero_smul2]

private theorem infinity_profile_split (hf : AdmissibleBandProfile p n ϖ f) :
    (ϖ • weightedIndicatorTable (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = linearInfinityProfile m k f + shiftedPositivePartProfile m k ϖ f := by
  funext i j μ
  simp only [weightedIndicatorTable, Pi.smul_apply, Pi.add_apply, linearInfinityProfile, shiftedPositivePartProfile]
  simp only [ZetaTheory.IsSaturated2.indicator2, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := mem_window_of_pos hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem neg_two_ne_neg_one : (-2 : ZMod p) ≠ -1 := fun h =>
  int_cast_neg_one_ne_neg_two (by push_cast; exact h.symm)

private theorem split_node_evals_eq_three_point_fun (hf : AdmissibleBandProfile p n ϖ f) {Z : SampleDomain → Fin (m + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    ∀ v ∈ threePoints p, (nodeShellPoint S n (projectivePointProfile m k ϖ f v) Z (lift p v) ⊞₂ nodeShellPoint S n (infinityRemainder m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = threePointFun S n (ϖ • weightedIndicatorTable (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • weightedIndicatorTable (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • weightedIndicatorTable (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v hWitness
  rw [scaled_indicator_eq_finite_profile]
  simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at hWitness
  rcases hWitness with rfl | rfl | rfl
  · have hne1 : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hLevelNe : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p none := hne1
    have hne2 : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p (some (-2)) := fun h =>
      int_cast_neg_one_ne_neg_two (Option.some_injective _ h)
    have hl : lift p (IntegralProjectivePoint.weightLevelSet p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, IntegralProjectivePoint.weightLevelSet]
      push_cast
      rw [if_pos rfl]
    rw [show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-1))) = finitePointProfile m ϖ f from if_neg hne1,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [threePointFun, if_neg hLevelNe, if_neg hne2, nodeShellPoint, eval_zero_table S hDataZ, MetricCone.box_zero]
  · have hne1 : IntegralProjectivePoint.weightLevelSet p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hLevelNe : IntegralProjectivePoint.weightLevelSet p (some (-2)) ≠ IntegralProjectivePoint.weightLevelSet p none := hne1
    have hl : lift p (IntegralProjectivePoint.weightLevelSet p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, IntegralProjectivePoint.weightLevelSet]
      push_cast
      rw [if_neg neg_two_ne_neg_one, if_pos rfl]
    rw [show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-2))) = finitePointProfile m ϖ f from if_neg hne1,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [threePointFun, if_neg hLevelNe, nodeShellPoint, eval_zero_table S hDataZ, MetricCone.box_zero, ite_true]
  · rw [show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p none) = linearInfinityProfile m k f from if_pos rfl,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p none) = shiftedPositivePartProfile m k ϖ f from if_pos rfl,
      show lift p (IntegralProjectivePoint.weightLevelSet p none) = none from rfl]
    simp only [threePointFun, nodeShellPoint, MetricCone.box_zero]
    rw [infinity_profile_split hf]
    unfold infinityShellPoint
    exact (ZeroEstimates.Cone.cone_add_eq_join S (fun α => decreasing_rows_linear_infinity hf _) (fun α => decreasing_rows_complement hf _) hDataZ).symm

private theorem pointwise_pairing_difference_eq_zero (hf : AdmissibleBandProfile p n ϖ f) (hMKLe : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (ZeroEstimates.cut2 p (finitePointProfile m ϖ f i j) μ : ℝ) * (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (ZeroEstimates.cut2 p (finitePointProfile m ϖ f i j) μ : ℝ) * (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (ZeroEstimates.cut2 p (linearInfinityProfile m k f i j) μ : ℝ) * (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (ZeroEstimates.cut2 p ((shiftedPositivePartProfile m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ))
    - 2 * ∑ i, ZetaTheory.ProjectiveLineShells.rho2 m i * ∑ j ∈ Finset.range n,
        (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ) * (ZeroEstimates.cut2 p (totalDegreeCutoffMonomialTable r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (centered_diagonal_sum_eq_zero m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [finitePointProfile, linearInfinityProfile, shiftedPositivePartProfile, totalDegreeCutoffMonomialTable, Function.comp_apply, Fin.val_rev, ZetaTheory.ProjectiveLineShells.rho2]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := mem_window_of_pos       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

private theorem combined_pairing_eq_scaled_self_pairing (hW : ZeroEstimates.StandardWindowConventions) (hf : AdmissibleBandProfile p n ϖ f) (hMKLe : m + k = r) :
    tableGram p n (finitePointProfile m ϖ f) (totalDegreeCutoffMonomialTable r m k f) + tableGram p n (finitePointProfile m ϖ f) (totalDegreeCutoffMonomialTable r m k f) +
      tableGram p n (linearInfinityProfile m k f) (totalDegreeCutoffMonomialTable r m k f) + tableGramRev p n (shiftedPositivePartProfile m k ϖ f) (totalDegreeCutoffMonomialTable r m k f) - rhoWeightedEnergy p n (totalDegreeCutoffMonomialTable r m k f) =
      ϖ * tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) := by
  have hP : IsDecreasingTable n (totalDegreeCutoffMonomialTable r m k f) := decreasingTable_levelTable hf
  have hReversedFamilyCondition : IsDecreasingTable n (shiftedPositivePartProfile m k ϖ f ∘ Fin.rev) := fun i => decreasing_rows_complement hf _
  rw [reversed_pairing_eq_rev, pairing_eq_integral (decreasing_rows_finite_profile hf) hP, pairing_eq_integral (decreasing_rows_linear_infinity hf) hP, pairing_eq_integral hReversedFamilyCondition hP,
    linear_term_eq_integral hW hP, pairing_eq_integral hP hP]
  exact integral_linear_combination_eq (integrable_pairing_sum (decreasing_rows_finite_profile hf) hP) (integrable_pairing_sum (decreasing_rows_linear_infinity hf) hP) (integrable_pairing_sum hReversedFamilyCondition hP)
    (integrable_linear_term hW hP) (integrable_pairing_sum hP hP) _ (pointwise_pairing_difference_eq_zero hf hMKLe)

theorem table_gram_le_interp_gram (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f)
    (hMKLe : m + k = r) {Z : SampleDomain → Fin (m + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) ≤ pairing2 (normalizedThreePointFibreInterp S n ϖ m k f Z) (finiteShellPoint S n (totalDegreeCutoffMonomialTable r m k f) Z 0) := by
  classical
  have hBaseFamilyCondition : IsDecreasingTable n (totalDegreeCutoffMonomialTable r m k f) := decreasingTable_levelTable hf
  have hy : ∀ v : OnePoint (ZMod p), IsDecreasingTable n (projectivePointProfile m k ϖ f v) := by
    intro v
    by_cases hWitness : v = OnePoint.infty
    · rw [projectivePointProfile, if_pos hWitness]; exact decreasing_rows_linear_infinity hf
    · rw [projectivePointProfile, if_neg hWitness]; exact decreasing_rows_finite_profile hf
  have hy₀ : ∀ v : OnePoint (ZMod p), IsDecreasingTable n (infinityRemainder m k ϖ f v) := by
    intro v
    by_cases hWitness : v = OnePoint.infty
    · rw [infinityRemainder, if_pos hWitness]; exact decreasing_rows_complement hf
    · rw [infinityRemainder, if_neg hWitness]; exact zero_is_admissible
  have hAllValid : ∀ v : OnePoint (ZMod p), isModuliDominated p (infinityRemainder m k ϖ f v) := by
    intro v
    by_cases hWitness : v = OnePoint.infty
    · rw [infinityRemainder, if_pos hWitness]; exact complement_antitone_rows
    · rw [infinityRemainder, if_neg hWitness]; exact fun _ _ _ _ => le_rfl
  have hNonzeroSupportAux : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', totalDegreeCutoffMonomialTable r m k f i' l' μ ≠ 0) →
      projectivePointProfile m k ϖ f v i.castSucc l μ ≤ projectivePointProfile m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases hWitness : v = OnePoint.infty
    · rw [projectivePointProfile, if_pos hWitness]; exact linear_infinity_step_le i l μ
    · rw [projectivePointProfile, if_neg hWitness]; exact finite_profile_step_le hf i l μ
  have hConditionOfLiftNone : ∀ v : OnePoint (ZMod p), lift p v = none → isModuliDominated p (projectivePointProfile m k ϖ f v) := fun v hWitness => by
    have : v = OnePoint.infty := by rw [← level_set_lift_eq v, hWitness]; rfl
    subst this
    rw [projectivePointProfile, if_pos rfl]
    exact linear_infinity_antitone_rows
  have key := gram_fibreInterp_lower_bound S hW hn hDataZ hBaseFamilyCondition triangular_profile_interlacing (threePoints p) (projectivePointProfile m k ϖ f) (infinityRemainder m k ϖ f) hy hy₀
    hAllValid hNonzeroSupportAux (lift p) (lift p) level_set_lift_eq level_set_lift_eq hConditionOfLiftNone (fun _ => (0 : W.M.F)) (fun _ => zero_fixed_by_finite_coord_stabilizer) (some 0)
  have hZeroNodeAux := AuxiliaryTheory.PrimeCoordinates.projective_op_congr (C := threePoints p) (split_node_evals_eq_three_point_fun S (k := k) hf hDataZ) (IntegralProjectivePoint.weightLevelSet p (some 0))
  have hsum : ∑ v ∈ threePoints p, (tableGram p n (projectivePointProfile m k ϖ f v) (totalDegreeCutoffMonomialTable r m k f) + tableGramRev p n (infinityRemainder m k ϖ f v) (totalDegreeCutoffMonomialTable r m k f))
      - rhoWeightedEnergy p n (totalDegreeCutoffMonomialTable r m k f) = ϖ * tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) := by
    have hne1 : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : IntegralProjectivePoint.weightLevelSet p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hNegNodesNe : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p (some (-2)) := fun h =>
      int_cast_neg_one_ne_neg_two (Option.some_injective _ h)
    have hN : threePoints p = {IntegralProjectivePoint.weightLevelSet p (some (-1)), IntegralProjectivePoint.weightLevelSet p (some (-2)), IntegralProjectivePoint.weightLevelSet p none} := by
      ext x; simp [threePoints]
    have h1 : IntegralProjectivePoint.weightLevelSet p (some (-1)) ∉ ({IntegralProjectivePoint.weightLevelSet p (some (-2)), IntegralProjectivePoint.weightLevelSet p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hNegNodesNe, hne1⟩
    have h2 : IntegralProjectivePoint.weightLevelSet p (some (-2)) ∉ ({IntegralProjectivePoint.weightLevelSet p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-1))) = finitePointProfile m ϖ f from if_neg hne1,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-1))) = 0 from if_neg hne1,
      show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-2))) = finitePointProfile m ϖ f from if_neg hne2,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p (some (-2))) = 0 from if_neg hne2,
      show projectivePointProfile m k ϖ f (IntegralProjectivePoint.weightLevelSet p none) = linearInfinityProfile m k f from if_pos rfl,
      show infinityRemainder m k ϖ f (IntegralProjectivePoint.weightLevelSet p none) = shiftedPositivePartProfile m k ϖ f from if_pos rfl, weighted_pairing_zero_left]
    have := combined_pairing_eq_scaled_self_pairing hW hf hMKLe
    linarith
  rw [hsum] at key
  have hVarpiCastPos : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold normalizedThreePointFibreInterp
  rw [MetricCone.inner_smul_left2, ← hZeroNodeAux, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ hVarpiCastPos]
  calc tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) * ϖ = ϖ * tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) := mul_comm _ _
    _ ≤ _ := key

end ZetaTheory.IsSaturated2.InterpolationGramLowerBound
