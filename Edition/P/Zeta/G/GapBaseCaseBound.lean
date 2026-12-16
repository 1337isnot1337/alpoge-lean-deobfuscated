/- Reading edition
Shows truncations stay finite basic, signed digit subspaces are generated, and dimension
drop under intersection is at most card·mass, giving a uniform lower bound on the score
gap at level one.
-/

module

public import P.Zeta.G.GapStabilityUnderProfileChange
public import P.Zeta.G.GapZeroProfile

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace GapBaseCase

theorem isFiniteBasic_truncate {y : h.W.M.F} (hy : h.isFiniteBasic y) (A : ℝ≥0) : h.isFiniteBasic (y.truncate2 A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Filtration2.step_truncate]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [Filtration2.step_truncate]
    split_ifs
    · exact SubmoduleModel.Generated.top _
    · exact hy.2 a
    · exact SubmoduleModel.Generated.bot _

theorem is_finite_basic_zero : h.isFiniteBasic (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Filtration2.zero_step]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [Filtration2.zero_step]
    split_ifs
    · exact SubmoduleModel.Generated.top _
    · exact SubmoduleModel.Generated.bot _

theorem generated_signedDigit {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.isFiniteBasic (z v)) (b : ℕ) : h.W.Generated (stepTensor2 h z b) :=
  BasicFormula.generated_sigmaTensor h.toExt _ fun p => (hf p.1).2 _

theorem total_nonneg : 0 ≤ h.W.M.mass2 := by
  have h1 : FiniteRankModel.size2 (⊥ : h.W.M.Sub Unit) ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone bot_le
  rw [FiniteRankModel.dim_bot] at h1
  exact h1

theorem dim_sub_inf_le_card_mul_mass {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    FiniteRankModel.size2 S - FiniteRankModel.size2 (S ⊓ T) ≤ Fintype.card ι * h.W.M.mass2 := by
  have h0 : FiniteRankModel.size2 (⊥ : h.W.M.Sub ι) ≤ FiniteRankModel.size2 (S ⊓ T) := FiniteRankModel.dim_strictMono.monotone bot_le
  have h1 : FiniteRankModel.size2 S ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub ι) := FiniteRankModel.dim_strictMono.monotone le_top
  rw [FiniteRankModel.dim_bot] at h0
  rw [FiniteRankModel.dim_top] at h1
  linarith

end GapBaseCase

open GapBaseCase in
theorem exists_gap_lower_bound_at_one (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ExpansionData k), E.H ≤ H → E.IsAdapted (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.isFiniteBasic (z v)) → -C ≤ normalizedDegreeScoreDiff h E (truncateAll h z 1) 1 := by
  obtain ⟨C₁, hC₁, hCOneSpec⟩ := gap_stable_under_profile_change h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.mass2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (total_nonneg h)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ hLogTwoNonneg), ?_⟩
  intro E hE h₀ z hz
  have hZTransformSpec : ∀ v, h.isFiniteBasic (truncateAll h z 1 v) := fun v => isFiniteBasic_truncate h (hz v) _
  have h3 := hCOneSpec E hE h₀ 1 le_rfl (truncateAll h z 1) (fun _ => (0 : h.W.M.F)) (generated_signedDigit h _ hZTransformSpec 1)
    (generated_signedDigit h _ (fun _ => is_finite_basic_zero h) 1)
  rw [GapZeroProfile.gap_zero_profile_eq_zero h E h₀] at h3
  have hA := dim_sub_inf_le_card_mul_mass h (stepTensor2 h (truncateAll h z 1) 1) (stepTensor2 h (fun _ => (0 : h.W.M.F)) 1)
  have hB := dim_sub_inf_le_card_mul_mass h (stepTensor2 h (fun _ => (0 : h.W.M.F)) 1) (stepTensor2 h (truncateAll h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((FiniteRankModel.size2 (stepTensor2 h (truncateAll h z 1) 1) - FiniteRankModel.size2 (stepTensor2 h (truncateAll h z 1) 1 ⊓ stepTensor2 h (fun _ => (0 : h.W.M.F)) 1)) +
      (FiniteRankModel.size2 (stepTensor2 h (fun _ => (0 : h.W.M.F)) 1) -
        FiniteRankModel.size2 (stepTensor2 h (truncateAll h z 1) 1 ⊓ stepTensor2 h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end ZetaTheory.GridApproximation.Scatter
