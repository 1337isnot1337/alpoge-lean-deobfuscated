/- Reading edition
Develops commutative box-sum algebra and Abel summation inside a flat subcone to prove the
exact recombination identity rewriting a split sum plus its complement as a telescoped sum
of prefix box sums.
-/

module

public import P.Zeta.D.DescentStepConeElements

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.FlatConeAbelSummation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem box_left_comm2 (h : FlatSubcone 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.box_assoc2 hx hy hz, box_comm x y, h.box_assoc2 hy hx hz]

theorem foldr_box_mem (h : FlatSubcone 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (foldr_box_mem h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldr_box_add_eq_of_perm (h : FlatSubcone 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact box_left_comm2 h (hl y (by simp)) (hl x (by simp)) (foldr_box_mem h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finsetBoxSum_mem {σ : Type} (h : FlatSubcone 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 := by
  unfold coneSum
  refine foldr_box_mem h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem finset_box_sum_insert_of_flat {σ : Type} [DecidableEq σ] (h : FlatSubcone 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : coneSum (insert a s) u = u a ⊞₂ coneSum s u := by
  unfold coneSum
  rw [foldr_box_add_eq_of_perm h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def ratio_scalar_descends {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := coneSum Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem linear_combination_mem (h : FlatSubcone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : ratio_scalar_descends b c ∈ 𝒦 :=
  finsetBoxSum_mem h fun α _ => h.smul _ _ (hb α)

theorem box_add_linear_combination (h : FlatSubcone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    ratio_scalar_descends b c ⊞₂ ratio_scalar_descends b c' = ratio_scalar_descends b (c + c') := by
  unfold ratio_scalar_descends
  rw [← DigitPartitionGeometry.finsetBoxSum_box h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact DigitPartitionGeometry.finsetBoxSum_congr fun α _ => by rw [smul_box_smul_same]; rfl

theorem smul_linComb (a : ℝ≥0) (c : ι → ℝ≥0) : a • ratio_scalar_descends b c = ratio_scalar_descends b (a • c) := by
  unfold ratio_scalar_descends
  rw [DigitPartitionGeometry.smul_box_sum]
  exact DigitPartitionGeometry.finsetBoxSum_congr fun α _ => by rw [smul_smul]; rfl

theorem stepIntegral_eq_zero (h : FlatSubcone 𝒦) : ratio_scalar_descends b (0 : ι → ℝ≥0) = 0 := by
  unfold ratio_scalar_descends
  rw [DigitPartitionGeometry.finsetBoxSum_congr (v := fun _ => (0 : X)) fun α _ => by simp,
    DigitPartitionGeometry.cone_sum_const h h.zero, MetricCone.smul_zero2]

theorem finset_box_sum_linear_combination {σ : Type} [DecidableEq σ] (h : FlatSubcone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : coneSum s (fun j => ratio_scalar_descends b (c j)) = ratio_scalar_descends b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [DigitPartitionGeometry.finsetBoxSum_empty, Finset.sum_empty, stepIntegral_eq_zero h]
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat h ha fun i _ => linear_combination_mem h hb _, ih, box_add_linear_combination h hb, Finset.sum_insert ha]

theorem linear_combination_single_one2 [DecidableEq ι] (h : FlatSubcone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : ratio_scalar_descends b (Pi.single α 1) = b α := by
  unfold ratio_scalar_descends
  rw [← Finset.insert_erase (Finset.mem_univ α),
    finset_box_sum_insert_of_flat h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    DigitPartitionGeometry.finsetBoxSum_congr (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), MetricCone.zero_smul2],
    DigitPartitionGeometry.cone_sum_const h h.zero, MetricCone.smul_zero2, box_zero, Pi.single_eq_same, one_smul]

theorem sum_step_formula (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : FlatSubcone 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    coneSum (Finset.range n) (fun j => a j • coneSum (Finset.range (j + 1)) d) =
      coneSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, coneSum (Finset.range m) d ∈ 𝒦 := fun m => finsetBoxSum_mem h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [DigitPartitionGeometry.box_sum_range_succ h (fun i _ => h.smul _ _ (hD _)), ih,
      DigitPartitionGeometry.box_sum_range_succ h (fun i _ => h.smul _ _ (hd i))]
    have e1 : coneSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        coneSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          coneSum (Finset.range n) (fun i => a n • d i) := by
      rw [← DigitPartitionGeometry.finsetBoxSum_box h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine DigitPartitionGeometry.finsetBoxSum_congr fun i hi => ?_
      rw [smul_box_smul_same, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • coneSum (Finset.range (n + 1)) d = coneSum (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [DigitPartitionGeometry.box_sum_range_succ h (fun i _ => hd i), smul_box, DigitPartitionGeometry.smul_box_sum]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.box_assoc2 (finsetBoxSum_mem h fun i _ => h.smul _ _ (hd i)) (finsetBoxSum_mem h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem finsetBoxSum_smul_const {σ : Type} [DecidableEq σ] (h : FlatSubcone 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : coneSum s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [DigitPartitionGeometry.finsetBoxSum_empty, Finset.sum_empty, MetricCone.zero_smul2]
  | insert b s hb ih =>
    rw [finset_box_sum_insert_of_flat h hb fun i _ => h.smul _ _ hy, ih, smul_box_smul_same, Finset.sum_insert hb]

theorem abel_summation_split_complement (h : FlatSubcone 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (coneSum (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((coneSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      coneSum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (coneSum (Finset.range (j + 1)) d ⊞₂ (coneSum (Finset.range r) e ⊞₂ c)) := by
  have hE : coneSum (Finset.range r) e ∈ 𝒦 := finsetBoxSum_mem h fun i _ => he i
  have hY : coneSum (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, coneSum (Finset.range m) d ∈ 𝒦 := fun m => finsetBoxSum_mem h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have hWeightedPartialSumEq : (coneSum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (coneSum (Finset.range (j + 1)) d ⊞₂ (coneSum (Finset.range r) e ⊞₂ c))) =
      (coneSum (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (coneSum (Finset.range r) e ⊞₂ c) := by
    rw [DigitPartitionGeometry.finsetBoxSum_congr (v := fun j => (σ j - σ (j + 1)).toNNReal • coneSum (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (coneSum (Finset.range r) e ⊞₂ c)) fun j _ => smul_box _ _ _,
      DigitPartitionGeometry.finsetBoxSum_box h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      finsetBoxSum_smul_const h hY, Finset.range_eq_Ico, sum_step_formula σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi =>
      by rw [sum_step_formula σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [hWeightedPartialSumEq, smul_box, DigitPartitionGeometry.smul_box_sum]
  rw [DigitPartitionGeometry.finsetBoxSum_congr (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => smul_box _ _ _,
    DigitPartitionGeometry.finsetBoxSum_box h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have hWeightedBoxSumEq : (coneSum (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (coneSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      coneSum (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← DigitPartitionGeometry.finsetBoxSum_box h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine DigitPartitionGeometry.finsetBoxSum_congr fun j _ => ?_
    rw [smul_box_smul_same, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (coneSum (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := finsetBoxSum_mem h fun j _ => h.smul _ _ (hd j)
  have hB : (coneSum (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := finsetBoxSum_mem h fun j _ => h.smul _ _ (he j)
  have hC : (coneSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    finsetBoxSum_mem h fun j _ => h.smul _ _ (he j)
  rw [h.box_assoc2 hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.box_assoc2 hB hC (h.smul _ _ hc), hWeightedBoxSumEq]

end ZetaTheory.ZeroDensityData2.DescentStepComparison.FlatConeAbelSummation

end
