/- Reading edition
Bounds a profile integral under adding a filtration, applying dimension-preserving maps
and grading by a descending flag, and shows large rescalings of a centered atomless
filtration approach the graded bound.
-/

module

public import P.Auxiliary.I.IntegratedColumnDimensionCalculus
import P.Auxiliary.V.VanishingGradedColumnSpanError
import P.Auxiliary.R.ReparametrizationByStepFunctions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v)
include hm hWitness
theorem profileIntegral_add_left_le (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => z ⊞₂ y i) β ≤ integratedStepDimension v y β + Fintype.card ρ * z.mean2 := by
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, firstMoment_eq_columnSpanFiltration hm hWitness, ← ColumnSpanTheory2.firstMoment_powFiltration, add_comm, ← Filtration2.degree_box]
  exact Filtration2.firstMoment_mono (ColumnSpanTheory2.columnSpan_box_step_le_box_step hWitness z y β)
theorem profileIntegral_toFiltration_le {M' : FiniteRankModel.{u} K} (d : FiniteRankModel.DimensionPreservingMap M M') (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => d.toFiltration3 (y i)) β ≤ integratedStepDimension v y β :=
  integral_mono (integrable_centered_column_dim (d.mass2.trans hm) hWitness _ β) (integrable_centered_column_dim hm hWitness y β)
    fun _ => sub_le_sub_right (ColumnSpanTheory2.dim_columnSpan_map_le d _) _
theorem antitone_profileIntegral_scaled_add {z : M.F} (hz : z.mean2 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ rhoPrime h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [box_comm, ← Filtration2.box_smul_add, box_comm, box_comm (y i)]
  simp only [split]
  simpa [Filtration2.degree_smul, hz] using profileIntegral_add_left_le hm hWitness (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem graded_scaled_add_le {z : M.F} (hz : z.mean2 = 0) (C : M.DescendingFlag)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    integratedStepDimension v (fun i => C.gradedFiltration (ϱ • z ⊞₂ y i)) β ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) β := by
  have admissibleMultiplicityFamilies : ∀ x, pairing2 (C.pushforward2.toFiltration3 z) (C.pushforward2.toFiltration3 x) = pairing2 z x := fun x => C.preserves_pairing_of_additivity hC (by
    rw [pairing2, dist_self_box, normOf_box_sq, inner_self]
    ring)
  have box : ∀ i, C.gradedFiltration (ϱ • z ⊞₂ y i) = C.pushforward2.toFiltration3 (ϱ • z) ⊞₂ C.gradedFiltration (y i) := fun i =>
    C.pushforward2.transfer_add_of_inner_eq (by rw [C.pushforward2.transfer_smul, inner_smul_left2, inner_smul_left2, admissibleMultiplicityFamilies])
  simp only [box]
  simpa [C.pushforward2.transfer_preserves_degree, Filtration2.degree_smul, hz] using
    profileIntegral_add_left_le (C.pushforward2.mass2.trans hm) hWitness (C.pushforward2.toFiltration3 (ϱ • z)) (fun i => C.gradedFiltration (y i)) β
private theorem eventually_scaled_le_graded_zero {z : M.F} (hz : z.mean2 = 0) (hAtom : ∀ a, z.extendedGroupLaw {a} = 0) (C : M.DescendingFlag)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).SupportedIn ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) 0 ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(ColumnSpanTheory2.tendsto_window_sum_of_atomless (κ := κ) (g := g) (ξ := ξ) C hAtom).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small hRhoBound
  linarith [ColumnSpanTheory2.graded_integral_loss_le_window_sum C hg hy hRhoBound hm hWitness ξ.2, graded_scaled_add_le hm hWitness hz C hC y 0 ϱ]
theorem eventually_scaled_le_graded {z : M.F} (hz : z.mean2 = 0) (hAtom : ∀ a, z.extendedGroupLaw {a} = 0) (C : M.DescendingFlag)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).translate2 (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).truncate2 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => Filtration2.tendsto_dist_truncate (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.inducedMap.mass2 = 1 := C.pushforward2.mass2.trans hm
  have hTruncateDiff : integratedStepDimension v (fun i => C.gradedFiltration ((x i).truncate2 n)) 0 - integratedStepDimension v (fun i => C.gradedFiltration (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).truncate2 n) := by
    refine (le_abs_self _).trans ((abs_column_integral_sub_le_sum_dist hm' hWitness _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FiniteRankModel.DescendingFlag.induced_eq_graded_filtration, dist_comm] using C.pushforward2.lipschitz_one_transfer.dist_le_mul (x i) ((x i).truncate2 n)
  filter_upwards [eventually_scaled_le_graded_zero hm hWitness hz hAtom C hC (fun i => Filtration2.truncate_supportedIn (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have controlled_approx_of_same_point : integratedStepDimension v (fun i => ϱ • z ⊞₂ x i) 0 - integratedStepDimension v (fun i => ϱ • z ⊞₂ (x i).truncate2 n) 0 ≤
      ∑ i, dist (x i) ((x i).truncate2 n) := by
    refine (le_abs_self _).trans ((abs_column_integral_sub_le_sum_dist hm hWitness _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_box_eq_of_compatible (ϱ • z) (x i) (ϱ • z) ((x i).truncate2 n)
  have raise : integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β = integratedStepDimension v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [column_integral_eq_translate hm hWitness _ β, x, box_comm (ϱ • z), Filtration2.box_translate_left]
  have hFiltrationEq : integratedStepDimension v (fun i => C.gradedFiltration (y i)) β = integratedStepDimension v (fun i => C.gradedFiltration (x i)) 0 := column_integral_eq_translate hm' hWitness _ β
  linarith
end

end AuxiliaryTheory
