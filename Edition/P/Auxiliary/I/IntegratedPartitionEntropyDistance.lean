/- Reading edition
Uses finite sets of breakpoints to bound distances between images of adapted chains by
integrating a sum of square roots of conditional entropies.
-/

module

public import P.Auxiliary.P.PartitionPathFirstLayerDecomposition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.DyadicApproximation
open MetricCone PartitionPath

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}

def importedHeightGapProof (I : Finset N) (Y Y' : CoordIndex N) : ℝ := √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y)

theorem entropy_gap_nonneg (I : Finset N) (Y Y' : CoordIndex N) : 0 ≤ importedHeightGapProof I Y Y' := by unfold importedHeightGapProof; positivity

theorem entropy_gap_self (I : Finset N) (Y : CoordIndex N) : importedHeightGapProof I Y Y = 0 := by simp [importedHeightGapProof]

theorem dist_unit_steps_of_le (m : PointModel N) {Z Y : CoordIndex N} (hDataZ : Z.On2 I) (le : Z ≤ Y) :
    dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) = √(partitionEntropy I Z - partitionEntropy I Y) := by
  have hY : Y.On2 I := hDataZ.trans le
  rw [((GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal).2.2 I _ _ (admissible_F hDataZ) (admissible_F hY)
    (compatible_F_and_pairing_of_le hDataZ le).1).2.1]
  have sq := dist_sq_eq_pairings (supported_F hDataZ) (supported_F hY)
  rw [(compatible_F_and_pairing_of_le hDataZ le_rfl).2, (compatible_F_and_pairing_of_le hY le_rfl).2, (compatible_F_and_pairing_of_le hDataZ le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ quantileDist I (PartitionPath.F Z) (PartitionPath.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_embed_le_sqrt_sum (m : PointModel N) {Y Y' : CoordIndex N} (hY : Y.On2 I) (hY' : Y'.On2 I) :
    dist (m.F (PartitionPath.F Y)) (m.F (PartitionPath.F Y')) ≤ importedHeightGapProof I Y Y' := by
  have hDataZ : (Y ⊓ Y').On2 I := le_inf hY hY'
  rw [importedHeightGapProof, ← dist_unit_steps_of_le m hDataZ inf_le_left, ← dist_unit_steps_of_le m hDataZ inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def HasBreakpoints (x : PartitionPath N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem HasBreakpoints.mono {B B' : Finset ℝ} (h : HasBreakpoints x B) (le : B ⊆ B') : HasBreakpoints x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem exists_positive_breakpoints (h : x.Adapted2 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ HasBreakpoints x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun hReverseLe => ne (le_antisymm (h.mono hst) ((h.mono hReverseLe).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have hSLeFiberSup : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le hSLeFiberSup⟩) with hlt | hle
  · exact hlt.not_ge hSLeFiberSup
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, hLtR⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨hLtR, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem HasBreakpoints.combined_hypotheses {B : Finset ℝ} (h : HasBreakpoints x B) {a : ℝ} (ha : 0 ≤ a) :
    HasBreakpoints (combined_hypotheses a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [DyadicApproximation.combined_hypotheses, cut_out_in_weight_of_pos _ hs, cut_out_in_weight_of_pos _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b hb2 => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, hb2⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem HasBreakpoints.eq_top_of_empty_breakpoints (h : HasBreakpoints x ∅) (on : x.Adapted2 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integral_Ioi_split_constant_head {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem dist_le_integral_of_breakpoints (m : PointModel N) (n : ℕ) : ∀ {x x' : PartitionPath N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.ImportedChain → x'.ImportedChain → x.Adapted2 I → x'.Adapted2 I → HasBreakpoints x B → HasBreakpoints x' B →
    IntegrableOn (fun t => importedHeightGapProof I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, importedHeightGapProof I (x t) (x' t) := by
  have base : ∀ {x x' : PartitionPath N}, x.ImportedChain → x'.ImportedChain → x.Adapted2 I → x'.Adapted2 I → HasBreakpoints x ∅ → HasBreakpoints x' ∅ →
      IntegrableOn (fun t => importedHeightGapProof I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, importedHeightGapProof I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.eq_top_of_empty_breakpoints h ht, hB'.eq_top_of_empty_breakpoints h' ht]
    simp [this, entropy_gap_self]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : PartitionPath N}, HasBreakpoints y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht hPowAux4 =>
      hy t a ht hPowAux4 fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (tail_chain_and_adapted h ha.le).1 (tail_chain_and_adapted h' ha.le).1 (tail_chain_and_adapted h ha.le).2 (tail_chain_and_adapted h' ha.le).2
      (hB.combined_hypotheses ha.le) (hB'.combined_hypotheses ha.le)
    obtain ⟨localWitness, eq⟩ := integral_Ioi_split_constant_head (f := fun t => importedHeightGapProof I (x t) (x' t)) (c := importedHeightGapProof I (x a) (x' a)) ha
      (fun t ht hPowAux4 => by rw [first hB t ht hPowAux4, first hB' t ht hPowAux4])
      (fun t ht => by rw [combined_hypotheses, combined_hypotheses, cut_out_in_weight_of_pos _ ht, cut_out_in_weight_of_pos _ ht]) int
    refine ⟨localWitness, ?_⟩
    rw [eq, map_eq_scaled_first_add_tail m hx h (a := ⟨a, ha.le⟩) ha (first hB), map_eq_scaled_first_add_tail m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ le)
    exact (MetricCone.dist_smul_smul _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_embed_le_sqrt_sum m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem dist_le2 (m : PointModel N) (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : x.Adapted2 I) (h' : x'.Adapted2 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, importedHeightGapProof I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := exists_positive_breakpoints h
  obtain ⟨B', pos', hB'⟩ := exists_positive_breakpoints h'
  exact (dist_le_integral_of_breakpoints m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_of_agree_after (m : PointModel N) (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : x.Adapted2 I) (h' : x'.Adapted2 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → importedHeightGapProof I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (dist_le2 m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, importedHeightGapProof I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => entropy_gap_nonneg _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, entropy_gap_self]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end AuxiliaryTheory.DyadicApproximation
