/- Reading edition
Builds a cone filtration from a fine partition of the admissible window and decreasing
profiles, then proves finite degree, stabilizer invariance of fibers, nonnegative
pairings, and a degree bound by an integral.
-/

module
public import P.AuxiliaryBounds.C.CellSlopeProfileCorrection

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

def windowProfileFamily (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (admissibleInterval p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (admissibleInterval p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def partitionConeFiltration (S : Scheme2 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : SampleDomain → ZMod (p ^ n)) : FrobeniusProjectiveFiltration p W.M :=
  coneFamily S n N' U (cellSlope n U A C) (correctedLowerProfile n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem isDecreasingProfile_of_subwindow (hW : StandardWindowConventions) {V : Set ℝ} (hV : MeasurableSet V) (hVSubsetWindow : V ⊆ admissibleInterval p) {j : ℕ}
    (hj : j ≤ n) : IsDecreasingProfile n (prefixProfile j (indicatorWeight V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [prefixProfile]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [prefixProfile]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := hVSubsetWindow hμ
        rw [hW.1 p] at h
        simp only [indicatorWeight, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [indicatorWeight, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [prefixProfile]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [prefixProfile]
    rw [if_neg (by omega)]

theorem fineWindowPartition_props {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ admissibleInterval p) ∧ ∀ m, n ≤ m → cellSlope n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, hloLt, hsub⟩ := hlo i
    exact lt_of_lt_of_le hloLt (hsub hμ).1
  · funext i
    simp [cellSlope, not_lt.2 hm]

omit [Fintype J] in
theorem windowProfile_measurable_bounded (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (windowProfileFamily p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |windowProfileFamily p n A C ρ k μ| ≤ B := by
  have hSetEq10 : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨boundA, hBA⟩ := hA.2.1
  obtain ⟨boundC, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [windowProfileFamily, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) hSetEq10,
      boundA + boundC, fun μ => ?_⟩
    by_cases hμ : μ ∈ admissibleInterval p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ boundA := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ boundC := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have hZero10 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [windowProfileFamily, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real hSetEq10, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ admissibleInterval p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem partitionCone_hasFiniteDegree (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) : (partitionConeFiltration S n N' U A C E₁ E₂).HasFiniteDegree2 := by
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  exact (cone_family_properties S hW hN' hE hU.1 hU.2.1 hUI (cellSlope n U A C) hγ
    (correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem partitionCone_fiber_fixed (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) :
    ∀ s : OnePoint (PrimeFieldClosure p), Invariant2 (pair2 E₁ E₂) ((partitionConeFiltration S n N' U A C E₁ E₂).eval2 s) := by
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  exact (cone_family_properties S hW hN' hE hU.1 hU.2.1 hUI (cellSlope n U A C) hγ
    (correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem partitionCone_gram_nonneg_of_fixed (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) :
    ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) (partitionConeFiltration S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hφ := correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have hCombine : ∀ {b e : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n b → IsDecreasingProfile n e → ∀ w,
      0 ≤ pairing2 u (pairedCone S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (nondegenerate_shear (p := p) hE w).1
    simp only [pairedCone, component2]
    have h1 := gram_layered_digit_sum_nonneg S hb (Uniform2.of_pair_left hl) hu
    have h2 := gram_layered_digit_sum_nonneg S he (Uniform2.snd hl) hu
    rw [inner_comm] at h1 h2
    linarith [inner_box_left_of_compatible u (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) (layeredDigitSum S n e (projectiveCompanion E₁ E₂ w))]
  unfold partitionConeFiltration coneFamily
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [inner_smul_right2]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := avg_gram_le_gram_averaged S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => hCombine ?_ ?_ w)) hg
    · exact isDecreasingProfile_of_subwindow hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact isDecreasingProfile_of_subwindow hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [ProjectiveFiltration.gram_constantLift]
    exact hCombine hφ hφ _

theorem extendedDegree_finsetBoxSum_le {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → ProjectiveFiltration Λ M) : (coneSum t ξ).extendedDegree ≤ ∑ i ∈ t, (ξ i).extendedDegree := by
  have h0 : (0 : ProjectiveFiltration Λ M).extendedDegree = 0 := by
    rw [← MetricCone.zero_smul2 (0 : ProjectiveFiltration Λ M), ProjectiveFiltration.extended_degree_smul]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : ProjectiveFiltration Λ M).extendedDegree ≤ (l.map fun i => (ξ i).extendedDegree).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (ProjectiveFiltration.extendedDegree_box_le _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem partitionCone_degree_le_integral (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) :
    (partitionConeFiltration S n N' U A C E₁ E₂).degree4 ≤ ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
  classical
  haveI hfm : IsFiniteMeasure (logMeasure p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold logMeasure
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hSetEq10 : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).HasFiniteDegree2 :=
    fun q hq => averaged_filtration_hasFiniteDegree S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have hSumBound : (partitionConeFiltration S n N' U A C E₁ E₂).extendedDegree ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ENNReal) * (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).extendedDegree := by
    unfold partitionConeFiltration coneFamily
    refine (ProjectiveFiltration.extendedDegree_box_le _ _).trans ?_
    rw [ProjectiveFiltration.extendedDegree_constantLift, add_zero]
    exact (extendedDegree_finsetBoxSum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ProjectiveFiltration.extended_degree_smul _ _))
  have hIndexPairs : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ENNReal) * (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).extendedDegree ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (partitionConeFiltration S n N' U A C E₁ E₂).degree4 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ℝ) * (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).degree4 := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hIndexPairs) hSumBound
    rw [ENNReal.toReal_sum hIndexPairs] at h
    simpa only [ProjectiveFiltration.degree4, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ℝ) * (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).degree4 ≤
        (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := averaged_filtration_degree_le S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have hPairNonneg : 0 ≤ weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2)) := by
      unfold weightInner
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have hTorusLeP : ∀ i μ, (indicatorWeight (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (indicatorWeight (U i)) (indicatorWeight (U i)) ≤
      ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (indicatorWeight (U i) μ : ℝ) * indicatorWeight (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (cellSlope n U A C m i : ℝ) * ((indicatorWeight (U i) μ : ℝ) * indicatorWeight (U i) μ)) (logMeasure p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hTorusLeP i μ) (hTorusLeP i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have hSumEq : ∀ μ, ∑ i, (cellSlope n U A C m i : ℝ) * ((indicatorWeight (U i) μ : ℝ) * indicatorWeight (U i) μ) =
        (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold weightedIndicatorSum2
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [indicatorWeight, Set.indicator_of_mem hμ]
        ring
      · simp [indicatorWeight, Set.indicator_of_notMem hμ]
    have hOutsideZero : ∀ μ, μ ∉ admissibleInterval p → (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [weightedIndicatorSum_eq_zero _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨boundA, hBA⟩ := hA.2.1
    obtain ⟨boundC, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (logMeasure p) := by
      refine Integrable.of_bound (((measurable_weightedIndicatorSum hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((boundA : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ admissibleInterval p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := weightedIndicatorSum_le_diff (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) ≤ boundA := by
          have : weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ boundA := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [hOutsideZero μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (admissibleInterval p) (logMeasure p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((logMeasure p).restrict (admissibleInterval p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((boundA : ℝ) + boundC) * p) ((ae_restrict_iff' hSetEq10).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ boundA := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ boundC := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have hZero10 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ boundA + boundC := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (indicatorWeight (U i)) (indicatorWeight (U i))
        = ∫ μ, ∑ i, (cellSlope n U A C m i : ℝ) * ((indicatorWeight (U i) μ : ℝ) * indicatorWeight (U i) μ) ∂logMeasure p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p :=
          integral_congr_ae (ae_of_all _ hSumEq)
      _ = ∫ μ in admissibleInterval p, (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hOutsideZero).symm
      _ ≤ ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int hSetEq10 fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := weightedIndicatorSum_le_diff (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (weightedIndicatorSum2 U (cellSlope n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (partitionConeFiltration S n N' U A C E₁ E₂).degree4
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (cellSlope n U A C q.1 q.2 : ℝ) * (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂).degree4 := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (indicatorWeight (U i)) (indicatorWeight (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p :=
          Finset.sum_le_sum fun m _ => h3 m

end ZeroEstimates.Cone.WindowPartition
