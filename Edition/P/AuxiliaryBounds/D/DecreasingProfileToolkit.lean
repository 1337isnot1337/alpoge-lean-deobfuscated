/- Reading edition
Collects closure properties of decreasing profiles under scaling and sums, explicit forms
of ramp indicator splits, cut-out and log inner product scaling rules, box sum convexity
facts, and a diagonal double sum identity.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.I.IndependentFlatConeBoxSums
public import P.AuxiliaryBounds.W.WindowWeightsAndSlopeSumGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ProfileToolkit
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem measurable_rampIndicator {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicatorWeight U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem torusConjugate_le {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (μ : ℝ) : indicatorWeight U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [indicatorWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [indicatorWeight, hμ]

omit [Fact p.Prime] in
theorem cutOut_rampIndicator {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
  funext μ
  by_cases h : μ ∈ admissibleInterval p
  · simp [ZeroEstimates.cut2, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [ZeroEstimates.cut2, h, indicatorWeight, hμ]

theorem smul_le_of_le_one {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem isDecreasingProfile_zero : IsDecreasingProfile n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem isDecreasingProfile_smul3 {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem isDecreasingProfile_add {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem isDecreasingProfile_sum {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, IsDecreasingProfile n (a i)) :
    IsDecreasingProfile n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (isDecreasingProfile_zero (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact isDecreasingProfile_add (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem isDecreasingProfile_truncatedRamp {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {j : ℕ} (hj : j ≤ n) :
    IsDecreasingProfile n (prefixProfile j (indicatorWeight U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold prefixProfile
    split_ifs
    · exact measurable_rampIndicator hU
    · exact measurable_const
  · unfold prefixProfile
    split_ifs
    · exact torusConjugate_le hUI μ
    · simp
  · unfold prefixProfile
    split_ifs <;> first | omega | simp
  · unfold prefixProfile
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem isDecreasingProfile_upperSplit {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : IsDecreasingProfile n (complementaryLayerProfile U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold complementaryLayerProfile
    split_ifs
    · exact measurable_rampIndicator hU
    · exact (measurable_rampIndicator hU).const_smul _
    · exact measurable_const
  · unfold complementaryLayerProfile
    split_ifs
    · exact torusConjugate_le hUI μ
    · exact (smul_le_of_le_one tsub_le_self _ μ).trans (torusConjugate_le hUI μ)
    · simp
  · unfold complementaryLayerProfile
    split_ifs <;> first | omega | exact le_rfl | exact smul_le_of_le_one tsub_le_self _ μ | simp
  · unfold complementaryLayerProfile
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem isDecreasingProfile_lowerSplit {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : IsDecreasingProfile n (partialLayerProfile U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold partialLayerProfile
    split_ifs
    · exact measurable_rampIndicator hU
    · exact (measurable_rampIndicator hU).const_smul _
    · exact measurable_const
  · unfold partialLayerProfile
    split_ifs
    · exact torusConjugate_le hUI μ
    · exact (smul_le_of_le_one hε _ μ).trans (torusConjugate_le hUI μ)
    · simp
  · unfold partialLayerProfile
    split_ifs <;> first | omega | exact le_rfl | exact smul_le_of_le_one hε _ μ | simp
  · unfold partialLayerProfile
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem lowerSplit_le_upperSplit {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    partialLayerProfile U m ε i μ ≤ complementaryLayerProfile U m ε i μ := by
  unfold partialLayerProfile complementaryLayerProfile
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem finsetBoxSum_mem {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X} (h : FlatSubcone 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_gram_le_gram_boxSum2 {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, pairing2 z (u i) ≤ pairing2 z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (l.map fun i => pairing2 z (u i)).sum ≤ pairing2 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [inner_box_left_of_compatible z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem exists_flat_cone_containing (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, IsDecreasingProfile n a → IsDecreasingProfile n c → pairedCone S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, hLattice6, hG, -⟩ := TensorConstruction.exists_renaming_transport S (nondegenerate_shear (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, IsDecreasingProfile n a → ∀ m, SupportedWeight p (ZeroEstimates.cut2 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [ZeroEstimates.cut2, h]
    · simp [ZeroEstimates.cut2, hμ]
  refine ⟨ℒ, hLattice6, fun a c ha hc => ?_⟩
  simp only [pairedCone, component2]
  exact hLattice6.box _ (finsetBoxSum_mem hLattice6 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (finsetBoxSum_mem hLattice6 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem shearPair_smul {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : pairedCone S n (t • a) (t • c) E₁ E₂ s = t • pairedCone S n a c E₁ E₂ s := by
  have hl := (nondegenerate_shear (p := p) hE s).1
  simp only [pairedCone, component2]
  rw [layeredDigitSum_smul S ha t hl.of_pair_left, layeredDigitSum_smul S hc t hl.snd, smul_box]

theorem cone_zero_eq_zero (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) : pairedCone S n 0 0 E₁ E₂ s = 0 := by
  have hl := (nondegenerate_shear (p := p) hE s).1
  simp only [pairedCone, component2]
  rw [layered_digit_sum_zero S hl.of_pair_left, layered_digit_sum_zero S hl.snd, box_zero]

theorem boxSum_shearPair {κ : Type} (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, IsDecreasingProfile n (a i)) (hc : ∀ i ∈ t, IsDecreasingProfile n (c i)) :
    coneSum t (fun i => w i • pairedCone S n (a i) (c i) E₁ E₂ s) =
      pairedCone S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, hLattice6, hmem⟩ := exists_flat_cone_containing S hE s
  induction t using Finset.induction_on with
  | empty => simp [cone_zero_eq_zero S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, IsDecreasingProfile n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, IsDecreasingProfile n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [MixedLift.HasCommonFlatCone.insert2 ⟨ℒ, hLattice6, fun j hj => hLattice6.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      projectiveForm_add_profiles S (isDecreasingProfile_smul3 hai _) (isDecreasingProfile_sum t fun j hj => isDecreasingProfile_smul3 (ha' j hj) _)
        (isDecreasingProfile_smul3 hci _) (isDecreasingProfile_sum t fun j hj => isDecreasingProfile_smul3 (hc' j hj) _) hE s,
      shearPair_smul S hai hci hE]

theorem map_join {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M M' : FiniteRankModel.{0} K}
    (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) (ξ η : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.hom φ hφ (ξ ⊞₂ η) = ProjectiveFiltration.hom φ hφ ξ ⊞₂ ProjectiveFiltration.hom φ hφ η :=
  Filtration2.map_box _ _ _ (ApproximableFamily.hom_inf φ hφ) ξ η

theorem toFiltration_smul2 {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M M' : FiniteRankModel.{0} K}
    (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) (t : ℝ≥0)
    (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration.hom φ hφ (t • ξ) = t • ProjectiveFiltration.hom φ hφ ξ :=
  Filtration2.map_smul2 _ _ _ t ξ

theorem toFiltration_zero {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M M' : FiniteRankModel.{0} K}
    (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) {σ : Type}
    (s : Finset σ) (u : σ → ProjectiveFiltration Λ M) : ProjectiveFiltration.hom φ hφ (coneSum s u) = coneSum s fun i => ProjectiveFiltration.hom φ hφ (u i) := by
  unfold coneSum
  have key : ∀ l : List σ,
      ProjectiveFiltration.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => ProjectiveFiltration.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact Filtration2.map_zero3 _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [map_join, ih]
  exact key _

omit [Fact p.Prime] in
theorem cutOut_smul (c : ℝ≥0) (g : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (c • g) = c • ZeroEstimates.cut2 p g := by
  funext μ
  by_cases h : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, h]

theorem logInner_smul (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : weightInner p (c • g) (d • g') = c * d * weightInner p g g' := by
  simp only [weightInner, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem blockGram_smul_smul (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    blockMinGram p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p g') := by
  simp only [blockMinGram, cutOut_smul, logInner_smul, Finset.sum_mul]

theorem blockGram_smul_right (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    blockMinGram p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * weightInner p (ZeroEstimates.cut2 p (a k)) (ZeroEstimates.cut2 p g) := by
  simp only [blockMinGram, cutOut_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := logInner_smul (p := p) 1 (β k) (ZeroEstimates.cut2 p (a k)) (ZeroEstimates.cut2 p g)
  simpa using h

theorem logInner_rampIndicator_disjoint {U U' : Set ℝ} (h : Disjoint U U') : weightInner p (indicatorWeight U) (indicatorWeight U') = 0 := by
  have h0 : ∀ μ, (indicatorWeight U μ : ℝ) * indicatorWeight U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [indicatorWeight, hμ']
    · simp [indicatorWeight, hμ]
  simp [weightInner, h0]

omit [Fact p.Prime] in
theorem truncatedRamp_eq (j : ℕ) (g : ℝ → ℝ≥0) :
    prefixProfile j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold prefixProfile
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem upperSplit_eq (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    complementaryLayerProfile U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • indicatorWeight U := by
  funext k
  unfold complementaryLayerProfile
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem lowerSplit_eq (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    partialLayerProfile U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • indicatorWeight U := by
  funext k
  unfold partialLayerProfile
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sum_sum_diag_offdiag {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v hvMem
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, hvMem⟩
    rw [← Finset.add_sum_erase t _ hvMem, hA v hvMem,
      Finset.sum_congr rfl fun w hw => hB v hvMem w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem hvMem, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end ZeroEstimates.ProfileToolkit
