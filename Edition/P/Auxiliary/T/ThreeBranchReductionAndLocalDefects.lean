/- Reading edition
Given the four-point hypotheses and a Laurent volume bound at c/a, obtains a lower bound for the
four-branch adjusted degree by imposing the fourth jet on three branches and summing local defects.
-/

module

public import P.Auxiliary.F.FourPointCoprimeHeightBound
public import P.Auxiliary.F.FourPointIntersectionHeightBound
public import P.Auxiliary.L.LocalDefectLowerBoundsAtPrimes
public import P.Auxiliary.B.BinomialRowFactorizationHeightBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel Matrix SubmoduleModel.Sub
variable {A : ArithmeticModel}

def threeBranchMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem threeBranchMatrices_det (v : Fin 3) : (threeBranchMatrices v).det = 1 := by fin_cases v <;> simp [threeBranchMatrices]

theorem cast_threeBranchMatrices_det_ne_zero (v : Fin 3) : (intMatrixCast ℚ (threeBranchMatrices v)).det ≠ 0 := by
  rw [intMatrixCast, ← Int.cast_det, threeBranchMatrices_det]
  simp

theorem threeBranchMatrices_norm_le_one (v : Fin 3) : matrixHeight (threeBranchMatrices v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [threeBranchMatrices]

namespace FourPointHypotheses
variable {a b c : ℕ} {E : LocalModels.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : LocalPointData A} (h : FourPointHypotheses a b c E R₀ R₁ ν)
include h

theorem threeBranchMatrices_first_row (v : Fin 3) : intMatrixCast ℚ (threeBranchMatrices v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.fourFormRows v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [threeBranchMatrices]

theorem pairwise_first_rows_independent : Pairwise fun v w : Fin 3 => intMatrixCast ℚ (threeBranchMatrices v) 0 0 * intMatrixCast ℚ (threeBranchMatrices w) 0 1 ≠
    intMatrixCast ℚ (threeBranchMatrices v) 0 1 * intMatrixCast ℚ (threeBranchMatrices w) 0 0 := fun v w hvw => by
  simpa only [h.threeBranchMatrices_first_row] using E.pairwise_first_rows_independent ((Fin.castSucc_injective 3).ne hvw)

def threeBranchData : IntegralSupportData A 3 :=
  ⟨⟨fun v => intMatrixCast ℚ (threeBranchMatrices v), cast_threeBranchMatrices_det_ne_zero, h.pairwise_first_rows_independent, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, threeBranchMatrices,
    fun _ => rfl, threeBranchMatrices_det, fun _ => h.fin _, 1, threeBranchMatrices_norm_le_one⟩

theorem threeBranch_totalRadius : h.threeBranchData.totalRadius = 3 * R₀ := by simp [threeBranchData, LocalModels.Data2.totalRadius]

theorem threeBranch_sections_le_branch (e : ℕ) (v : Fin 3) : h.threeBranchData.sectionSpace e ≤ branchSpace (intMatrixCast ℚ (threeBranchMatrices v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem sections_eq_threeBranch_inf_jet {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.sectionSpace e = h.threeBranchData.sectionSpace e ⊓ (LocalModels.jetStepSpace (E.z 3) R₁).comap2 (intMatrixCast ℚ (truncatedSymPowMatrix (a : ℤ) c (2 * R₁) e)) := by
  rw [sections_eq_inf_last_branchSpace E h.threeBranchData.toData2 h.threeBranchMatrices_first_row (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    cast_truncSymPow he, ← branchSpace_eq_comap_jet (Nat.cast_ne_zero.2 h.c_ne_zero) (E.det 3) (congrFun h.fourFormRows 3) h.fourth_integerSteps he, h.range]
  rfl

theorem twice_last_radius_le_twice_total : 2 * R₁ ≤ 2 * E.totalRadius := by rw [h.totalRadius]; omega

theorem jet_block_map_eq_top : integerMatrixImage (fromCols (truncatedSymPowMatrix (a : ℤ) c (2 * R₁) (2 * E.totalRadius)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (blockSum2 (h.threeBranchData.sectionSpace (2 * E.totalRadius)) (LocalModels.jetStepSpace (E.z 3) R₁)) = ⊤ := by
  refine map_fromCols_eq_top_of_dim _ ?_
  rw [← h.sections_eq_threeBranch_inf_jet h.twice_last_radius_le_twice_total, mass_sections_of_twice_radius_le E le_rfl, mass_sections_of_twice_radius_le h.threeBranchData.toData2 (by rw [h.threeBranch_totalRadius, h.totalRadius]; omega),
    mass_jetStepSpace h.fourth_integerSteps, h.threeBranch_totalRadius, A.mass, h.totalRadius]
  simp [threeBranchData, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : DegreeTheory A)

include d in
theorem branch_terms_le_sum_localDefect :
    A.globalValuationPairing a (E.z 3) (E.z 0) + A.globalValuationPairing b (E.z 3) (E.z 1) + A.globalValuationPairing c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).firstMoment) * (R₁ - (E.z 3).firstMoment) - profileMoment (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).firstMoment) * (R₁ - (E.z 3).firstMoment) - profileMoment (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).firstMoment) * (R₁ - (E.z 3).firstMoment) - profileMoment (E.z 3) R₁)) ≤
    ∑ ℓ ∈ primeDivisors a ∪ primeDivisors b ∪ primeDivisors c, Real.log ℓ * A.localDefect ℓ
      (fromCols (truncatedSymPowMatrix (a : ℤ) c (2 * R₁) (2 * E.totalRadius)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (blockSum2 (h.threeBranchData.sectionSpace (2 * E.totalRadius)) (LocalModels.jetStepSpace (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : threeBranchMatrices v 0 0 * a + threeBranchMatrices v 0 1 * c = u) =>
    global_defect_lower_bound d (generated_sections_of_finite_basic h.threeBranchData.toData2 h.threeBranchData.fin _) (h.fin v.castSucc) (h.fin 3) h.fourth_integerSteps (threeBranchMatrices_det v)
      (h.threeBranch_sections_le_branch _ v) h.jet_block_map_eq_top hu fun j i => e ▸ pow_dvd_truncSymPow_mul_symPow h.twice_last_radius_le_twice_total _ _ j i
  have h₀ := one 0 h.a_ne_zero (by simp [threeBranchMatrices])
  have h₁ := one 1 h.b_ne_zero (by simp [threeBranchMatrices, ← h.add])
  have h₂ := one 2 h.c_ne_zero (by simp [threeBranchMatrices])
  rw [sum_codimProfile_mul_affine h.fourth_integerSteps (R₀ - Filtration2.firstMoment _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint_primeDivisors h.a_ne_zero h.c_ne_zero h.coprime_a_c,
    disjoint_primeDivisors h.b_ne_zero h.c_ne_zero h.coprime_b_c⟩), Finset.sum_union (disjoint_primeDivisors h.a_ne_zero h.b_ne_zero h.coprime_ab)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem fourBranch_adjustedDegree_lower_bound {m : ℝ} (hLaurentAtRatio : d.rationalVolume (stepTensor (E.z 0) R₀) (laurentEvaluation (c / a) R₀) ≤
      (E.z 0).firstMoment * Real.log (c / a) + m) :
    d.adjustedSubspaceDegree ν (h.threeBranchData.sectionSpace (2 * E.totalRadius)) - d.adjustedFiltrationDegree ν (E.z 3) + A.globalValuationPairing a (E.z 3) (E.z 0) + A.globalValuationPairing b (E.z 3) (E.z 1) +
        A.globalValuationPairing c (E.z 3) (E.z 2) + d.laurentVolumeCorrection (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.totalRadius + ∑ v, (E.z v).firstMoment) * (R₁ - (E.z 3).firstMoment) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.totalRadius + R₀)) + sizeLogCost (2 * E.totalRadius + 2 * R₁) + 2 * R₁ * (m + 3 * sizeLogCost (4 * R₀ + 3)) +
          3 * sizeLogCost ((2 * R₀ + 2) * (2 * R₁) + (2 * E.totalRadius + 2 * R₁))) ≤
      d.adjustedSubspaceDegree ν (E.sectionSpace (2 * E.totalRadius)) := by
  have hΓ := generated_sections_of_finite_basic h.threeBranchData.toData2 h.threeBranchData.fin (2 * E.totalRadius)
  have hS : ∀ j : Fin (2 * R₁), A.Generated ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have jet_block_map_eq_top := h.jet_block_map_eq_top
  rw [integerMatrixImage, cast_fromCols_right_one, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, cast_truncSymPow h.twice_last_radius_le_twice_total] at jet_block_map_eq_top
  have first : h.threeBranchData.sectionSpace (2 * E.totalRadius) ≤ coefficientStepSpace (E.z 0) R₀ (2 * E.totalRadius) := by
    simpa [threeBranchMatrices, branchSpace_one] using h.threeBranch_sections_le_branch (2 * E.totalRadius) 0
  obtain ⟨q, hq, real⟩ := exists_augmented_height_bound d h.a_pos (h.add ▸ Nat.le_add_right a b) h.twice_last_radius_le_twice_total hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first jet_block_map_eq_top hLaurentAtRatio
  have hIntersectionDegree := adjustedDegree_inf_comap_ge d _ ν hΓ (generated_productSub hS) h.jet_block_map_eq_top (primeDivisors a ∪ primeDivisors b ∪ primeDivisors c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.primeFactors_disjoint_support ⟨b * c * (a + c), by ring⟩ h.a_ne_zero, h.primeFactors_disjoint_support ⟨a * c * (a + c), by ring⟩ h.b_ne_zero⟩,
        h.primeFactors_disjoint_support ⟨a * b * (a + c), by ring⟩ h.c_ne_zero⟩) hq
  have star : d.adjustedSubspaceDegree ν (LocalModels.jetStepSpace (E.z 3) R₁) = -d.adjustedFiltrationDegree ν (E.z 3) := by
    rw [d.adjustedD_eq_neg_sum ν (h.fin 3) h.fourth_integerSteps, neg_neg, sum_Ioc_eq_sum_fin R₁ fun i => d.adjustedSubspaceDegree ν ((E.z 3).step i)]
    exact d.adjustedDegree_sigmaTensor ν hS
  have loc := h.branch_terms_le_sum_localDefect d
  rw [← LocalModels.jetStepSpace, ← h.sections_eq_threeBranch_inf_jet h.twice_last_radius_le_twice_total, star, cast_truncSymPow h.twice_last_radius_le_twice_total, Fintype.card_fin, Fintype.card_fin] at hIntersectionDegree
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.b_ne_zero)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.c_ne_zero)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', sum_codimProfile_mul_affine h.fourth_integerSteps (((2 * E.totalRadius : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.totalRadius : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).firstMoment) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (abs_firstMoment_le_radius h.fourth_integerSteps)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (abs_firstMoment_le_radius (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).firstMoment) * (R₁ - (E.z 3).firstMoment) - profileMoment (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).firstMoment ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).firstMoment ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [profileMoment_nonneg (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).firstMoment ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.totalRadius * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (profileMoment_le (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).firstMoment) * (R₁ - 1 - (E.z 3).firstMoment) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have totalRadius : (E.totalRadius : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.totalRadius
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [totalRadius] at real e₃ ⊢
  linarith

end FourPointHypotheses
end FourPointHeights
end AuxiliaryTheory
