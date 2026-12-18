/- Reading edition
Builds step paths from weighted lists of partitions and computes their level weights. It
shows such paths are imported, adapted and comparable, and expresses their Gram pairing as
an integral of weight products.
-/

module

public import P.Auxiliary.P.PullbackPathsAndEntropyContinuity
public import P.Auxiliary.P.PartitionPathScalingAndSplitting
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.E.EquivariantModelPermutationAction

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StepPathGramFormula

open AuxiliaryTheory AuxiliaryTheory.BinaryEncoding MetricCone

def toBoundedStep : List (ConfigPartition CoordSlot × ℝ) → PartitionPath CoordSlot
  | [] => cut2 fun _ => ⊤
  | p :: l => cut2 fun t => if t ≤ p.2 then p.1 else toBoundedStep l (t - p.2)

def Good (I : Finset CoordSlot) (l : List (ConfigPartition CoordSlot × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.DependsOnlyOn I ∧ 0 ≤ p.2

def levelWeight4 (I : Finset CoordSlot) (l : List (ConfigPartition CoordSlot × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ partitionEntropy I p.1 then p.2 else 0).sum

theorem stepPath_nil {t : ℝ} (ht : 0 < t) : toBoundedStep [] t = ⊤ := by
  simp [toBoundedStep, cut2, not_le.2 ht]

theorem stepPath_cons (Y : ConfigPartition CoordSlot) (a : ℝ) (l : List (ConfigPartition CoordSlot × ℝ)) {t : ℝ} (ht : 0 < t) :
    toBoundedStep ((Y, a) :: l) t = if t ≤ a then Y else toBoundedStep l (t - a) := by
  simp [toBoundedStep, cut2, not_le.2 ht]

theorem stepPath_of_nonpos (l : List (ConfigPartition CoordSlot × ℝ)) {t : ℝ} (ht : t ≤ 0) : toBoundedStep l t = ⊥ := by
  cases l <;> simp [toBoundedStep, cut2, ht]

theorem stepPath_top_or_mem (l : List (ConfigPartition CoordSlot × ℝ)) {t : ℝ} (ht : 0 < t) :
    toBoundedStep l t = ⊤ ∨ ∃ p ∈ l, toBoundedStep l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (stepPath_nil ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [stepPath_cons Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem Good.tail8 {I : Finset CoordSlot} {p : ConfigPartition CoordSlot × ℝ} {l : List (ConfigPartition CoordSlot × ℝ)} (h : Good I (p :: l)) :
    Good I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem stepPath_imported_adapted {I : Finset CoordSlot} {l : List (ConfigPartition CoordSlot × ℝ)} (h : Good I l) :
    (toBoundedStep l).IsPosAdapted ∧ (toBoundedStep l).AdaptedTo I := by
  induction l with
  | nil =>
    refine cut_out_chain_and_adapted monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show agreeOn I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.tail8
    have hY : Y.DependsOnlyOn I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have hYLeAll : ∀ s, 0 < s → Y ≤ toBoundedStep l s := fun s hs => by
      rcases stepPath_top_or_mem l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine cut_out_chain_and_adapted (φ := fun t => if t ≤ a then Y else toBoundedStep l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact hYLeAll _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem shift_stepPath_cons (Y : ConfigPartition CoordSlot) {a : ℝ} (ha : 0 < a) (l : List (ConfigPartition CoordSlot × ℝ)) :
    combined_hypotheses a (toBoundedStep ((Y, a) :: l)) = toBoundedStep l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [combined_hypotheses, cut2, ht, ite_true]; exact (stepPath_of_nonpos l ht).symm
  · simp only [combined_hypotheses, cut2, ht, ite_false]
    rw [stepPath_cons Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem stepPath_cons_zero (Y : ConfigPartition CoordSlot) (l : List (ConfigPartition CoordSlot × ℝ)) : toBoundedStep ((Y, 0) :: l) = toBoundedStep l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [stepPath_of_nonpos _ ht, stepPath_of_nonpos _ ht]
  · rw [stepPath_cons Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem constPath_eq_stepPath (Y : ConfigPartition CoordSlot) : PartitionPath.F Y = toBoundedStep [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [stepPath_of_nonpos _ ht]; simp [PartitionPath.F, ht]
  · rw [stepPath_cons Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [PartitionPath.F, ht, h₁]
    · simp only [PartitionPath.F, ht, h₁, ite_false]
      exact (stepPath_nil (by linarith [not_le.1 h₁])).symm

theorem sSup_level_constPath (I : Finset CoordSlot) (Y : ConfigPartition CoordSlot) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (four_point_height_bound I ((PartitionPath.F Y).rescaleTime a) r) = if r ≤ partitionEntropy I Y then a else 0 := by
  split_ifs with hY
  · have e : four_point_height_bound I ((PartitionPath.F Y).rescaleTime a) r = Ioc 0 a := by
      ext t
      simp only [four_point_height_bound, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra hPowAux4
        rw [scaled_unit_step_apply_of_pos Y ha ht, ite_eq_right hPowAux4, entropy_top] at hr'
        linarith
      · rintro ⟨ht, hPowAux4⟩
        exact ⟨ht, by rw [scaled_unit_step_apply_of_pos Y ha ht, ite_eq_left hPowAux4]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : four_point_height_bound I ((PartitionPath.F Y).rescaleTime a) r = ∅ := by
      ext t
      simp only [four_point_height_bound, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [scaled_unit_step_apply_of_pos Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [entropy_top]; exact hr
    rw [e, Real.sSup_empty]

theorem sSup_level_stepPath {I : Finset CoordSlot} {l : List (ConfigPartition CoordSlot × ℝ)} (h : Good I l) {r : ℝ} (hr : 0 < r) :
    sSup (four_point_height_bound I (toBoundedStep l) r) = levelWeight4 I l r := by
  induction l with
  | nil =>
    have e : four_point_height_bound I (toBoundedStep []) r = ∅ := by
      ext t
      simp only [four_point_height_bound, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [stepPath_nil ht, entropy_top]; exact hr
    simp [e, levelWeight4]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : levelWeight4 I ((Y, a) :: l) r = (if r ≤ partitionEntropy I Y then a else 0) + levelWeight4 I l r := by
      simp [levelWeight4]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [stepPath_cons_zero, ih h.tail8]
      simp
    · have hHeadEq : toBoundedStep ((Y, a) :: l) a = Y := by
        rw [stepPath_cons Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → toBoundedStep ((Y, a) :: l) t = toBoundedStep ((Y, a) :: l) a := by
        intro t ht hPowAux4
        rw [hHeadEq, stepPath_cons Y a l ht, ite_eq_left hPowAux4]
      rw [entropy_superlevel_sup_first_tail (stepPath_imported_adapted h).2 hpos first hr, hHeadEq, shift_stepPath_cons Y hpos, ih h.tail8,
        sSup_level_constPath I Y hpos hr]

theorem entropy_stepPath_le {I : Finset CoordSlot} {l : List (ConfigPartition CoordSlot × ℝ)} (h : Good I l) :
    ∀ t, 0 < t → partitionEntropy I (toBoundedStep l t) ≤ partitionEntropy I (agreeOn I) :=
  fun t ht => entropy_antitone I ((stepPath_imported_adapted h).2.pos t ht)

theorem stepPath_comparable {I : Finset CoordSlot} {S : Set (ConfigPartition CoordSlot)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (ConfigPartition CoordSlot × ℝ)} (h : Good I l) (h' : Good I l') (hLeftInS : ∀ p ∈ l, p.1 ∈ S)
    (hlPrimeMem2 : ∀ p ∈ l', p.1 ∈ S) : PartitionPath.ComparableOn I (toBoundedStep l) (toBoundedStep l') := by
  obtain ⟨hc, hon⟩ := stepPath_imported_adapted h
  obtain ⟨hc', hRestSpec⟩ := stepPath_imported_adapted h'
  refine ⟨hon, hRestSpec, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [join_at_of_nonpos hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [join_at_of_nonpos hc' ht]; exact le_sup_right
  rw [join_at_of_pos hon (not_le.1 hs), join_at_of_pos hRestSpec (not_le.1 ht)]
  rcases stepPath_top_or_mem l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases stepPath_top_or_mem l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (hLeftInS p hp) (hlPrimeMem2 q hq)

theorem gram_stepPath_eq_integral {K : Type} [Field K] (A : EquivariantModel K) {I : Finset CoordSlot} {S : Set (ConfigPartition CoordSlot)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (ConfigPartition CoordSlot × ℝ)} (h : Good I l) (h' : Good I l')
    (hLeftInS : ∀ p ∈ l, p.1 ∈ S) (hlPrimeMem2 : ∀ p ∈ l', p.1 ∈ S) :
    pairing2 (A.F (toBoundedStep l)) (A.F (toBoundedStep l')) = ∫ r in Ioc 0 (partitionEntropy I (agreeOn I)), levelWeight4 I l r * levelWeight4 I l' r := by
  rw [A.inner_embed_of_compatible (stepPath_comparable hS h h' hLeftInS hlPrimeMem2),
    quantile_inner_eq_integral_sup (stepPath_imported_adapted h).1 (stepPath_imported_adapted h).2 (stepPath_imported_adapted h').1 (stepPath_imported_adapted h').2 (entropy_stepPath_le h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [sSup_level_stepPath h hr.1, sSup_level_stepPath h' hr.1]

theorem inner_self {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : pairing2 p p = norm2 p ^ 2 := by
  simp only [pairing2, dist_self]; ring

theorem gram_zero_right3 {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : pairing2 p 0 = 0 := by
  simp only [pairing2, norm2, dist_self]; ring

theorem eq_of_norm_le_and_sq_le_gram {X : Type*} [MetricSpace X] [MetricCone X] {p q : X} (h₁ : pairing2 p p = pairing2 p q)
    (h₂ : pairing2 q q = pairing2 p q) : p = q := by
  have e : dist p q ^ 2 = pairing2 p p + pairing2 q q - 2 * pairing2 p q := by
    rw [inner_self, inner_self]; simp only [pairing2]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end ZetaTheory.GradedFlag.StepPathGramFormula
