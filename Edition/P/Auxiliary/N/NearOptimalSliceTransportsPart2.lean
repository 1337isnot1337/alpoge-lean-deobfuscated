/- Reading edition
Establishes ultrafilter limits for scheme parameters, defines slice base values and
near-optimal slices for normalized scheme values, and extracts normalized transports with
matching row and column marginals.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
public import P.Auxiliary.P.ProbabilityTransportEntropyLimits
import P.Auxiliary.S.SchemeTensorSliceSupportPart3
import P.Auxiliary.P.PrimeDivisibilityApproximationAssemblyPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeTransport
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem eventually_scale_and_size_bounds : ∀ᶠ p in slope_one_ingredients, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [slope_one_ingredients, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_fst_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) slope_one_ingredients atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem scheme_ultrafilter_le : (ingredientsUltrafilter : Filter (ℕ × ℕ)) ≤ slope_one_ingredients := Ultrafilter.of_le _

theorem tendsto_const_div_fst (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) ingredientsUltrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_fst_atTop.mono_left scheme_ultrafilter_le)

omit [Fintype ρ] [Fintype κ] in
theorem isStandard_withShifts {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) (β : κ → ℝ) :
    (s.withShifts β).IsStandard Q := hs

theorem integral_frequencySlice {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (coordinateSubmodule c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold coordinateSubmodule; split_ifs
  exacts [⟨∏ i, f i, by simp [scale2, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem normalizedValue_eq_zero_of_isEmpty [IsEmpty ρ] (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (j : ℕ)
    (L : ℝ) : normalizedSchemeValue φ s I j L = 0 := by
  simp [normalizedSchemeValue]

theorem normalizedValue_mono {φ ψ : WeightedValuationBounds (SchemeVertex E)} {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop}
    (hs : s.IsStandard Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : normalizedSchemeValue φ s I j L ≤ normalizedSchemeValue ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [normalizedSchemeValue]
  unfold normalizedSchemeValue
  gcongr
  exact φ.weighted_mono_of_typeClass ψ (tensorModel_ne_zero hs hj) _ fun n τ hp =>
    h _ (integral_frequencySlice _ (tensorModel_integral s j) n τ) hp

omit [DecidableEq ρ] in
theorem scheme_frequencyWeight_eq (s : PathScheme BinaryIndex ρ κ) (j : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ =
      ∑ i, colCount τ i * s.β i - ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j := by
  simp [frequencyWeight, typeWeights, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def sliceBaseValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : SchemeVertex E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (typeModel s I E j n τ) - ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + logBalancedWordCount I j)

theorem slice_le_shifted_normalizedValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) {j n : ℕ} (L : ℝ)
    {τ : SchemeVertex E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * β i) ≤
      normalizedSchemeValue φ (s.withShifts β) I j L := by
  replace h : typeModel (s.withShifts β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (sliceBaseValue φ (s.withShifts β) I j L n τ +
    ∑ i, (colCount τ i : ℝ) / n * (s.withShifts β).β i) ≤ _
  generalize s.withShifts β = t at h ⊢
  have key := φ.val_typeClass_add_le _ (typeWeights t I E j) _ n τ h
  rw [scheme_frequencyWeight_eq] at key
  unfold normalizedSchemeValue sliceBaseValue
  rw [typeWeights_eq_fst]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure NearOptimalSlice (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : SchemeVertex E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : typeModel s I E j n τ ≠ 0
  top : normalizedSchemeValue φ s I j L ≤
    Fintype.card ρ * (sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L)

theorem exists_nearOptimalSlice [Nonempty ρ] (φ : WeightedValuationBounds (SchemeVertex E)) {s : PathScheme BinaryIndex ρ κ}
    {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, NearOptimalSlice φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := ApproximationBounds3.exists_log_le_linear
    (max C (φ.G * ∑ _v : SchemeVertex E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, hTau, ht⟩ := φ.exists_typeClass_lower_bound (fun _ a => a.1) (typeWeights s I E j) (tensorModel_ne_zero hs hj) n
  rw [scheme_frequencyWeight_eq] at ht
  have hLogSuccNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, hTau, ?_⟩, ?_⟩
  · unfold normalizedSchemeValue sliceBaseValue
    rw [typeWeights_eq_fst]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) hLogSuccNonneg).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) hLogSuccNonneg).trans hm]

structure IsSliceTransport (v : Matrix ρ κ ℤ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = trueRowMultiplicity τ r
  col : ∀ i, ∑ r, π r i = colCount τ i

theorem exists_sliceTransport {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}
    (h : typeModel s I E j n τ ≠ 0) : ∃ π, IsSliceTransport s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := MatrixConstruction2.exists_admissible_of_slice_ne_zero h
  exact ⟨MatrixConstruction2.jointMultiplicity r i, fun a c h0 =>
    MatrixConstruction2.joint_count_eq_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (MatrixConstruction2.sum_joint_count_row r i a).trans (congrFun ho.row a),
    fun c => (MatrixConstruction2.sum_joint_count_col r i c).trans (congrFun ho.mapVector c)⟩

def normalizeTransport (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section normalizeTransport
variable {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_row_sum (h : IsSliceTransport s.v τ π) (r : ρ) :
    ∑ i, normalizeTransport π n r i = trueRowMultiplicity τ r / n := by
  simp only [normalizeTransport, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_col_sum (h : IsSliceTransport s.v τ π) (i : κ) :
    ∑ r, normalizeTransport π n r i = colCount τ i / n := by
  simp only [normalizeTransport, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_row_entropy (h : IsSliceTransport s.v τ π) :
    rowEntropy (normalizeTransport π n) = ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n) := by
  simp only [rowEntropy, h.normalized_row_sum]

theorem IsSliceTransport.of_sliceTransport (h : IsSliceTransport s.v τ π) (hn : 0 < n)
    (h0 : typeModel s I E j n τ ≠ 0) : IsProbabilityTransport s.v (normalizeTransport π n) where
  nonneg r i := by unfold normalizeTransport; positivity
  supp r i hWitness := by simp [normalizeTransport, h.supp r i hWitness]
  total := by
    classical
    simp only [h.normalized_row_sum, ← sum_div, ← Nat.cast_sum, (typeClass_sums_eq h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end normalizeTransport

end AuxiliaryTheory.PlanarValuation.SchemeTransport
