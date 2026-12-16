/- Reading edition
Turns an antitone sequence of partitions and nonnegative weights into step lists. It
proves linearity of the Gram pairing in the weights and finds a flat subcone containing
all images of an eventually constant sequence.
-/

module

public import P.Zeta.S.StepPathGramFormula

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StepPathGramFormula

open AuxiliaryTheory AuxiliaryTheory.BinaryEncoding MetricCone

variable {K : Type} [Field K] (A : EquivariantModel K) {I : Finset CoordSlot} (Y : ℕ → ConfigPartition CoordSlot) (n : ℕ)

def antitoneStepList (w : Fin (n + 1) → ℝ) : List (ConfigPartition CoordSlot × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem range_isChain_of_antitone (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem mem_stepList_range (w : Fin (n + 1) → ℝ) : ∀ p ∈ antitoneStepList Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem stepList_isGrowth (hon : ∀ i, (Y i).DependsOnlyOn I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : Good I (antitoneStepList Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem levelWeight_stepList_eq_sum (w : Fin (n + 1) → ℝ) (r : ℝ) :
    levelWeight4 I (antitoneStepList Y n w) r = ∑ k, if r ≤ partitionEntropy I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [levelWeight4, antitoneStepList, List.map_ofFn, List.sum_ofFn]
  rfl

theorem levelWeight_stepList_add (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    levelWeight4 I (antitoneStepList Y n (w + v)) r = levelWeight4 I (antitoneStepList Y n w) r + levelWeight4 I (antitoneStepList Y n v) r := by
  rw [levelWeight_stepList_eq_sum, levelWeight_stepList_eq_sum, levelWeight_stepList_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem levelWeight_stepList_smul (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    levelWeight4 I (antitoneStepList Y n fun k => c * w k) r = c * levelWeight4 I (antitoneStepList Y n w) r := by
  rw [levelWeight_stepList_eq_sum, levelWeight_stepList_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem levelWeight_stepList_nonneg {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ levelWeight4 I (antitoneStepList Y n w) r := by
  rw [levelWeight_stepList_eq_sum]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem levelWeight_stepList_le_sum {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    levelWeight4 I (antitoneStepList Y n w) r ≤ ∑ k, w k := by
  rw [levelWeight_stepList_eq_sum]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem measurable_levelWeight_stepList (w : Fin (n + 1) → ℝ) :
    Measurable fun r => levelWeight4 I (antitoneStepList Y n w) r := by
  simp_rw [levelWeight_stepList_eq_sum]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrableOn_levelWeight_mul {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (hWitness : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => levelWeight4 I (antitoneStepList Y n w) r * levelWeight4 I (antitoneStepList Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((measurable_levelWeight_stepList w).mul (measurable_levelWeight_stepList v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (levelWeight_stepList_nonneg hw r) (levelWeight_stepList_nonneg hWitness r))]
  exact mul_le_mul (levelWeight_stepList_le_sum hw r) (levelWeight_stepList_le_sum hWitness r) (levelWeight_stepList_nonneg hWitness r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def stepPoint (w : Fin (n + 1) → ℝ) : A.M.F := A.F (toBoundedStep (antitoneStepList Y n w))

variable {Y n}

theorem gram_stepPoint_eq_integral (hon : ∀ i, (Y i).DependsOnlyOn I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hWitness : ∀ k, 0 ≤ v k) : pairing2 (stepPoint A Y n w) (stepPoint A Y n v) =
      ∫ r in Ioc 0 (partitionEntropy I (agreeOn I)), levelWeight4 I (antitoneStepList Y n w) r * levelWeight4 I (antitoneStepList Y n v) r :=
  gram_stepPath_eq_integral A (range_isChain_of_antitone anti) (stepList_isGrowth hon anti hw) (stepList_isGrowth hon anti hWitness) (mem_stepList_range w)
    (mem_stepList_range v)

theorem gram_stepPoint_add_right (hon : ∀ i, (Y i).DependsOnlyOn I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (hWitness : ∀ k, 0 ≤ v k) :
    pairing2 (stepPoint A Y n u) (stepPoint A Y n (w + v)) = pairing2 (stepPoint A Y n u) (stepPoint A Y n w) + pairing2 (stepPoint A Y n u) (stepPoint A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (hWitness k)
  rw [gram_stepPoint_eq_integral A hon anti hu hwv, gram_stepPoint_eq_integral A hon anti hu hw, gram_stepPoint_eq_integral A hon anti hu hWitness,
    ← integral_add (integrableOn_levelWeight_mul hu hw _) (integrableOn_levelWeight_mul hu hWitness _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [levelWeight_stepList_add, mul_add]

theorem gram_stepPoint_smul_right (hon : ∀ i, (Y i).DependsOnlyOn I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    pairing2 (stepPoint A Y n u) (stepPoint A Y n fun k => c * w k) = c * pairing2 (stepPoint A Y n u) (stepPoint A Y n w) := by
  have hCMulWNonneg : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [gram_stepPoint_eq_integral A hon anti hu hCMulWNonneg, gram_stepPoint_eq_integral A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [levelWeight_stepList_smul]
  ring

theorem normFromZero_nonneg3 {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : 0 ≤ norm2 x := by
  unfold norm2; exact dist_nonneg

theorem gram_zero_left2 {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : pairing2 0 p = 0 := by
  rw [inner_comm, gram_zero_right3]

theorem exists_flat_subcone_of_antitone (hon : ∀ i, (Y i).DependsOnlyOn I) (anti : Antitone Y) (diagonal_equalizer_stable : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, FlatSubcone 𝒦 ∧ ∀ i, A.F (PartitionPath.F (Y i)) ∈ 𝒦 := by
  have mixed_add_zero_eq_zeta : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      stepPoint A Y n w ⊞₂ stepPoint A Y n v = stepPoint A Y n (w + v) := by
    intro w v hw hWitness
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (hWitness k)
    have hWeightedComparison := gram_stepPoint_add_right A hon anti hwv hw hWitness
    have hIneqLeft := gram_stepPoint_add_right A hon anti hw hw hWitness
    have hIneqRight := gram_stepPoint_add_right A hon anti hWitness hw hWitness
    have c₁ := inner_comm (stepPoint A Y n (w + v)) (stepPoint A Y n w)
    have c₂ := inner_comm (stepPoint A Y n (w + v)) (stepPoint A Y n v)
    have c₃ := inner_comm (stepPoint A Y n v) (stepPoint A Y n w)
    have hsq : norm2 (stepPoint A Y n w ⊞₂ stepPoint A Y n v) ^ 2 =
        pairing2 (stepPoint A Y n (w + v)) (stepPoint A Y n w) + pairing2 (stepPoint A Y n (w + v)) (stepPoint A Y n v) := by
      rw [normOf_box_sq, ← inner_self, ← inner_self]
      linarith
    have hn : norm2 (stepPoint A Y n (w + v)) ^ 2 = norm2 (stepPoint A Y n w ⊞₂ stepPoint A Y n v) ^ 2 := by
      rw [← inner_self, hWeightedComparison, hsq]
    exact (eq_add_of_norm_le ((sq_eq_sq₀ (normFromZero_nonneg3 _) (normFromZero_nonneg3 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = stepPoint A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, eq_of_norm_le_and_sq_le_gram ?_ ?_⟩
    · rw [gram_zero_left2, gram_zero_left2]
    · rw [gram_zero_left2, gram_stepPoint_eq_integral A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [levelWeight_stepList_eq_sum]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, eq_of_norm_le_and_sq_le_gram ?_ ?_⟩
    · rw [inner_smul_left2, inner_comm, inner_smul_left2, inner_smul_left2, gram_stepPoint_smul_right A hon anti hw hw a]
    · rw [gram_stepPoint_smul_right A hon anti haw hw a, inner_comm, gram_stepPoint_smul_right A hon anti hw hw a, inner_smul_left2,
        gram_stepPoint_smul_right A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hWitness, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (hWitness k), mixed_add_zero_eq_zeta hw hWitness⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hWitness, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [mixed_add_zero_eq_zeta hw hWitness]
    exact gram_stepPoint_add_right A hon anti hu hw hWitness
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have hYRevEq : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (diagonal_equalizer_stable i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, levelWeight4 I [(Y i, 1)] r = levelWeight4 I (antitoneStepList Y n (Pi.single k 1)) r := by
      intro r
      rw [levelWeight_stepList_eq_sum, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), hYRevEq]
      simp [levelWeight4]
    have hg : Good I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := range_isChain_of_antitone anti
    have hg' := stepList_isGrowth hon anti he
    rw [constPath_eq_stepPath]
    unfold stepPoint
    apply eq_of_norm_le_and_sq_le_gram
    · rw [gram_stepPath_eq_integral A hS hg hg hm hm, gram_stepPath_eq_integral A hS hg hg' hm (mem_stepList_range _)]
      simp_rw [hl]
    · rw [gram_stepPath_eq_integral A hS hg' hg' (mem_stepList_range _) (mem_stepList_range _), gram_stepPath_eq_integral A hS hg hg' hm (mem_stepList_range _)]
      simp_rw [hl]

end ZetaTheory.GradedFlag.StepPathGramFormula
