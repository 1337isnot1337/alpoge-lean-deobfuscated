/- Reading edition
Recovers truncated decreasing profiles by summing successive differences and establishes
associativity, permutation invariance, and finite sum formulas for box addition in flat
subcones.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.AuxiliaryBounds.O.OrthogonalDigitWindowDecomposition
public import P.AuxiliaryBounds.P.PrefixPartitionSumsAndGrowthFunctions
public import P.AuxiliaryBounds.L.LogarithmicMeasureUniqueness
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.AuxiliaryBounds.B.BoxSumControlledApproximation
public import P.AuxiliaryBounds.W.WeightedSupportSumGaussianMoments

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ProfileLayerDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def windowedProfileDifference (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := ZeroEstimates.cut2 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then windowedProfileDifference p a m else 0

theorem is_window_weight_cut_out {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : SupportedWeight p (ZeroEstimates.cut2 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (admissibleInterval p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem admissible_sum (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, isAdmissibleWeight p (f q)) :
    isAdmissibleWeight p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isAdmissibleWeight.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem sum_low_eq {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (hZeroTerm : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = ZeroEstimates.cut2 p (a i) μ := by
  have hLowEqIf : ∀ m, low p a m i μ = if i ≤ m then ZeroEstimates.cut2 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low windowedProfileDifference
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [hLowEqIf]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, hZeroTerm n le_rfl]
    simp
  · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem range_box_sum_mem_and_gram {𝒦 : Set W.M.F} (h : FlatSubcone 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      coneSum (Finset.range k) u ∈ 𝒦 ∧ pairing2 z (coneSum (Finset.range k) u) = ∑ m ∈ Finset.range k, pairing2 z (u m)
  | 0, _ => by simp [DigitPartitionGeometry.finsetBoxSum_empty, h.zero, pairing2, norm2]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := range_box_sum_mem_and_gram h hz k fun i hi => hu i (by omega)
    rw [DigitPartitionGeometry.box_sum_range_succ h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : ResidueClosureModel p}

theorem box_assoc3 {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := DigitPartitionGeometry.box_translation_interchange h hy hz hx h.zero
  simp only [MetricCone.box_zero] at e
  rw [MetricCone.box_comm x (y ⊞₂ z), e, MetricCone.box_comm y x]

theorem box_left_comm {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← box_assoc3 h hx hy hr, MetricCone.box_comm x y, box_assoc3 h hy hx hr]

theorem foldr_box_mem {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (foldr_box_mem h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldr_box_add_eq_of_perm {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact box_left_comm h (hl y (by simp)) (hl x (by simp)) (foldr_box_mem h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finsetBoxSum_mem {σ : Type} {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := by
  unfold coneSum
  refine foldr_box_mem h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem finset_box_sum_insert {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : coneSum (insert a s) u = u a ⊞₂ coneSum s u := by
  unfold coneSum
  rw [foldr_box_add_eq_of_perm h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem finset_box_sum_union {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : coneSum (s ∪ t) u = coneSum s u ⊞₂ coneSum t u := by
  induction s using Finset.induction_on with
  | empty => simp [DigitPartitionGeometry.finsetBoxSum_empty]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, finset_box_sum_insert h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, finset_box_sum_insert h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (box_assoc3 h (hu a (by simp)) (finsetBoxSum_mem h fun i hi => hs i (Finset.mem_union_left _ hi))
      (finsetBoxSum_mem h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem finset_box_sum_product {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : FlatSubcone 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    coneSum (s ×ˢ t) u = coneSum s fun α => coneSum t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [DigitPartitionGeometry.finsetBoxSum_empty]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have hInsertProdEqUnion : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [hInsertProdEqUnion, finset_box_sum_union h hd fun q _ => hu q, DigitPartitionGeometry.cone_sum_map h f fun i _ => hu (f i), ih,
      finset_box_sum_insert h ha fun α _ => finsetBoxSum_mem h fun β _ => hu (α, β)]
    rfl

end ZeroEstimates.Cone.ProfileLayerDecomposition
