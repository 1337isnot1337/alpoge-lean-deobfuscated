/- Reading edition
Bounds weighted local defects of joint jet matrices and derives the section degree and
defect bound and the good reduction bound for C ≥ 90.
-/

module

public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.J.JointJetDegreeLowerBounds
public import P.Auxiliary.S.SupportReductionDefectBounds
public import P.ZeroEstimates.N.NaturalTripleProductLogNonnegativity

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem sq_mul_log_product_nonneg (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_nat_triple_product_nonneg 2 H m

theorem sum_local_defect_log_le {k : ℕ} (E : IntegralSupportData A k) (hR : 1 ≤ E.degree2) {e : ℕ} (he : e ≤ 2 * E.degree2 + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  have h := SupportReduction.degree_sections_lower_with_defects E d hR he s
  have h0 := d.nonpos _ (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem section_degree_and_defect_of_bounds {C : ℝ} (hC : 90 ≤ C) : d.SectionDegreeAndDefectBound C := by
  intro k E e he hR
  have hm := sq_mul_log_product_nonneg E.H E.degree2
  refine ⟨?_, fun P => A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => SupportReduction.dim_sections_jump_le_localDefect E d h e⟩
  · have h := SupportReduction.degree_sections_lower_with_defects E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := sum_local_defect_log_le d E hR he s
    nlinarith

theorem good_reduction_of_section_bounds {C : ℝ} (hC : 90 ≤ C) : d.GoodReductionBound C := by
  intro k E
  refine ⟨SupportReduction.reductionDefect E, SupportReduction.reductionDefect_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => SupportReduction.norm_sq_eval_reduction E h hp hp', fun p hp => SupportReduction.dist_sq_reduce_eval_le E h hp⟩⟩
  have hm := sq_mul_log_product_nonneg E.H E.degree2
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hR
  · have : ∀ P ∈ s, SupportReduction.reductionDefect E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := SupportReduction.reductionDefect_le_sum_localDefect E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.degree2 := hR
    calc ∑ P ∈ s, SupportReduction.reductionDefect E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.degree2),
            A.localDefect P (SupportReduction.jointJetMatrix E (j + 1)) (SupportReduction.jointJetDomain E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (SupportReduction.reductionDefect_le_sum_localDefect E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.degree2), ∑ P ∈ s,
            A.localDefect P (SupportReduction.jointJetMatrix E (j + 1)) (SupportReduction.jointJetDomain E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.degree2), (∑ v, d.D (E.z v) + 90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.degree2 + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact sum_local_defect_log_le d E hR1 hj' s
      _ = 2 * E.degree2 * (∑ v, d.D (E.z v) + 90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.degree2 * (∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end ZeroEstimates.BoxEstimates
