/- Reading edition
Shows that at level zero a cone sum of the index scaled profile over window weights
decomposes as a nonnegative combination of finite block filtrations attached to submodules
inside the low part.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelZeroDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells.StandardDigitPoints

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem layered_sum_scaled_step {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (k : ℕ) {E : SampleDomain → ZMod (p ^ 1)} (hE : Uniform2 E) :
    ZeroEstimates.layeredDigitSum S 1 (k • ZeroEstimates.Cone.prefixProfile 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold ZeroEstimates.layeredDigitSum
  rw [Finset.range_one, finsetBoxSum_singleton]
  have h1 : (k • ZeroEstimates.Cone.prefixProfile 1 γ) 0 - (k • ZeroEstimates.Cone.prefixProfile 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [ZeroEstimates.Cone.prefixProfile, nsmul_eq_mul]
  have h2 : ZeroEstimates.cut2 p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ admissibleWindow p
    · simp [ZeroEstimates.cut2, hμ]
    · simp [ZeroEstimates.cut2, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.generator_smul_weight hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem line_span_le_low {a : LevelVector p 0} {d : ℕ} (ha : a ∈ AuxiliaryTheory.CoordinateModels.low p 0 d) :
    AuxiliaryTheory.CoordinateModels.linearCombo a 1 ≤ AuxiliaryTheory.CoordinateModels.low p 0 d := by
  unfold AuxiliaryTheory.CoordinateModels.linearCombo
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem basis_vector_mem_low {l d : ℕ} (h : l < d) : (basisVector l : LevelVector p 0) ∈ AuxiliaryTheory.CoordinateModels.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem cone_sum_eq_box_of_primitive {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → LevelVector p 0)
    (hA : ∀ α, IsPrimitive2 (A α)) (E : SampleDomain → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = coordForm ι (A α)) :
    ZeroEstimates.Cone.coneSum2 S 1 (fun α => k α • ZeroEstimates.Cone.prefixProfile 1 γ) E =
      coneSum Finset.univ fun α => (k α : ℝ≥0) • S.finiteBlockFiltration γ ι (AuxiliaryTheory.CoordinateModels.linearCombo (A α) 1) := by
  unfold ZeroEstimates.Cone.coneSum2
  congr 1
  funext α
  have hNondegE : Uniform2 fun ω => E ω α := by
    rw [hE α]
    exact nondegenerate_of_primitive (hA α)
  rw [layered_sum_scaled_step S hγ _ hNondegE, S.finiteBlockFiltration_linePoint hγ (hA α) le_rfl, hE α]

private theorem is_primitive_basis_vector3 (l : ℕ) : IsPrimitive2 (basisVector l : LevelVector p 0) := by
  rw [isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduceCoeffs, slotCompression] at h1

private def binomialRowVector (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : LevelVector p 0 :=
  ∑ l : Fin (r + 1), (pascalShiftMatrix r (v : ZMod (p ^ (0 + 1))) α l) • (basisVector (l : ℕ) : LevelVector p 0)

omit [Fact p.Prime] in
private theorem binomial_row_vector_apply_self (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (binomialRowVector (p := p) r v α) (α : ℕ) = 1 := by
  unfold binomialRowVector
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [pascalShiftMatrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem is_primitive_binomial_row_vector (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsPrimitive2 (binomialRowVector (p := p) r v α) := by
  rw [isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceCoeffs, Finsupp.mapRange_apply, binomial_row_vector_apply_self, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [slotCompression] at h1

omit [Fact p.Prime] in
private theorem binomial_row_vector_mem_low (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    binomialRowVector (p := p) r v α ∈ AuxiliaryTheory.CoordinateModels.low p 0 (r + 1) := by
  unfold binomialRowVector
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (basis_vector_mem_low l.2)

omit [Fact p.Prime] in
private theorem binomial_matrix_digit_index_eq_coord_form (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomialMatrix (v : ZMod (p ^ 1)) (digitIndex ι r ω) α) = coordForm ι (binomialRowVector (p := p) r v α) := by
  funext ω
  unfold binomialRowVector coordForm
  rw [MixedLift.direct_sum_transpose_mul_form]
  simp [ratio_scalar_descends, binomialMatrix, Matrix.mulVec, dotProduct, StandardDigitPoints.digitIndex]

theorem exists_level_zero_decomposition (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → Condition p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v = coneSum Finset.univ fun i => c i • S.finiteBlockFiltration (indicatorWeight U) ι (N i) := by
  have hγ : isWindowWeight p (indicatorWeight U) := isWindowWeight_identityIndicator hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => AuxiliaryTheory.CoordinateModels.linearCombo (basisVector (α : ℕ)) 1,
      fun α => line_span_le_low (basis_vector_mem_low α.2), ?_⟩
    exact cone_sum_eq_box_of_primitive S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => basisVector (α : ℕ))
      (fun α => is_primitive_basis_vector3 α) (digitIndex ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => AuxiliaryTheory.CoordinateModels.linearCombo (binomialRowVector r v α) 1,
      fun α => line_span_le_low (binomial_row_vector_mem_low r v α), ?_⟩
    exact cone_sum_eq_box_of_primitive S hγ (fun α => r - (α : ℕ)) (binomialRowVector r v) (is_primitive_binomial_row_vector r v) _ (binomial_matrix_digit_index_eq_coord_form v)

end ZetaTheory.ProjectiveLineShells.LevelZeroDecomposition
