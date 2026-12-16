/- Reading edition
For partitions on disjoint I and I′ with union J and j ≥ |J|, the log class-word count of the
meet lies at most C(j+1) below the sum. For j ≥ |J|+1, at most (2^j)^C′ permutation pairs
cover each balanced word pair with multiplicity within 2^(-j) relative error of the mean.
-/

module

public import P.Auxiliary.B.BalancedBinaryWordsAndPartitionEntropy
import P.Auxiliary.S.SupportedChainsAndWeightedCopies
import P.Auxiliary.P.PartitionPathRenamingInvariance
import P.Auxiliary.U.UniformSamplingOfGroupTranslates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {I I' J : Finset BinaryIndex} {j : ℕ}

def BalancedWord.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : BalancedWord J j) : BalancedWord I j × BalancedWord I' j := (ω.restrict h, ω.restrict h')

theorem BalancedWord.split_injective (h : I ⊆ J) (h' : I' ⊆ J) (hJSubsetUnion : J ⊆ I ∪ I') :
    Function.Injective (BalancedWord.split h h' : BalancedWord J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hJSubsetUnion n.2) with hn | hn
  · exact congrArg (fun η : BalancedWord I j × BalancedWord I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : BalancedWord I j × BalancedWord I' j => η.2.1 i ⟨n, hn⟩) e

private theorem BalancedWord.class_word_eq_iff {Y : ConfigPartition BinaryIndex} {ω ω' : BalancedWord I j} :
    ω.classWord Y = ω'.classWord Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [funext_iff, BalancedWord.classWord, partitionClass, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem BalancedWord.class_word_inf_eq_iff (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I') (ω ω' : BalancedWord J j) :
    ω.classWord (Y ⊓ Y') = ω'.classWord (Y ⊓ Y') ↔
      (ω.restrict h).classWord Y = (ω'.restrict h).classWord Y ∧ (ω.restrict h').classWord Y' = (ω'.restrict h').classWord Y' := by
  rw [← BalancedWord.class_word_eq_iff_restrict h hY, ← BalancedWord.class_word_eq_iff_restrict h' hY']
  simp only [BalancedWord.class_word_eq_iff]
  exact forall_and

private theorem card_image_inf_le_mul (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I') :
    #(univ.image (BalancedWord.classWord (Y ⊓ Y') : BalancedWord J j → ClassWord J j)) ≤
      #(univ.image (BalancedWord.classWord Y : BalancedWord I j → ClassWord I j)) *
        #(univ.image (BalancedWord.classWord Y' : BalancedWord I' j → ClassWord I' j)) := by
  let pair (ω : BalancedWord J j) := ((ω.restrict h).classWord Y, (ω.restrict h').classWord Y')
  have hfac : Function.FactorsThrough (BalancedWord.classWord (Y ⊓ Y')) pair := fun ω ω' e =>
    (BalancedWord.class_word_inf_eq_iff h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (BalancedWord.classWord (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem card_class_word_image_pos (hj : #I ≤ j) (Y : ConfigPartition BinaryIndex) :
    (0 : ℝ) < #(univ.image (BalancedWord.classWord Y : BalancedWord I j → ClassWord I j)) :=
  have := BalancedWord.nonempty_of_card_le2 hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem log_image_inf_bounds (I I' : Finset BinaryIndex) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConfigPartition BinaryIndex, Y.DependsOnlyOn I → Y'.DependsOnlyOn I' →
      logClassWordCount (Y ⊓ Y') (I ∪ I') j ≤ logClassWordCount Y I j + logClassWordCount Y' I' j ∧
      logClassWordCount Y I j + logClassWordCount Y' I' j ≤ logClassWordCount (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := log_count_entropy_error_bound I
  obtain ⟨C', hC'⟩ := log_count_entropy_error_bound I'
  obtain ⟨C'', hC''⟩ := log_count_entropy_error_bound (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logClassWordCount, logClassWordCount, logClassWordCount, ← Real.log_mul (card_class_word_image_pos hI Y).ne' (card_class_word_image_pos hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (card_class_word_image_pos hj _)
      (Nat.cast_le.2 (card_image_inf_le_mul subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [entropy_inf_of_disjoint_support hd hY hY'] at h₃
    linarith

private theorem log_image_agree_on_eq_log_card : logClassWordCount (agreeOn I) I j = logBalancedWordCount I j := by
  have hinj : Function.Injective (BalancedWord.classWord (agreeOn I) : BalancedWord I j → ClassWord I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extend2] using PartitionPathRenaming.agree_on_iff.1 (BalancedWord.class_word_eq_iff.1 e i) n n.2
  rw [logClassWordCount, card_image_of_injective _ hinj, card_univ, logBalancedWordCount]

private theorem log_image_le_log_card (hj : #I ≤ j) (Y : ConfigPartition BinaryIndex) : logClassWordCount Y I j ≤ logBalancedWordCount I j :=
  Real.log_le_log (card_class_word_image_pos hj Y) (Nat.cast_le.2 card_image_le)

private theorem balanced_word_card_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (BalancedWord I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (BalancedWord.nonempty_of_card_le2 hj))

private theorem balanced_word_card_le_pow : Fintype.card (BalancedWord I j) ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : BalancedWord I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_mul_le_pow_mul_union_card (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (BalancedWord I j) * Fintype.card (BalancedWord I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (BalancedWord (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hUnionCardLe : #(I ∪ I') ≤ j := by omega
  have hI := balanced_word_card_pos ((card_le_card subset_union_left).trans hUnionCardLe)
  have hI' := balanced_word_card_pos ((card_le_card subset_union_right).trans hUnionCardLe)
  have h := (hC j hUnionCardLe (agreeOn I) (agreeOn I') le_rfl le_rfl).2
  rw [log_image_agree_on_eq_log_card, log_image_agree_on_eq_log_card] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have hHalfLeLog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (balanced_word_card_pos hUnionCardLe)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (balanced_word_card_pos hUnionCardLe).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (log_image_le_log_card hUnionCardLe _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem exists_nearly_uniform_split_cover (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (hJSubsetUnion : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (BalancedWord J j) ≤
        lo * (Fintype.card (BalancedWord I j) * Fintype.card (BalancedWord I' j)) ∧
      (hi : ℝ) * (Fintype.card (BalancedWord I j) * Fintype.card (BalancedWord I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (BalancedWord J j) ∧
      ∀ (a : BalancedWord I j) (a' : BalancedWord I' j),
        #{c | ∃ ω : BalancedWord J j, ((g c).1 • ω.restrict h, (g c).2 • ω.restrict h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := hJSubsetUnion.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := card_mul_le_pow_mul_union_card hd
  let D := Fintype.card (BinaryAssignment I) * Fintype.card (BinaryAssignment I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hCardUnionLe : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (BalancedWord I j) * Fintype.card (BalancedWord I' j) with hN
  have hNPos : 0 < N :=
    mul_pos (balanced_word_card_pos ((card_le_card h).trans hCardUnionLe)) (balanced_word_card_pos ((card_le_card h').trans hCardUnionLe))
  have hNLePow : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul balanced_word_card_le_pow balanced_word_card_le_pow
  let p : ℝ := Fintype.card (BalancedWord (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (balanced_word_card_pos hCardUnionLe) hNPos
  have hPNEq : p * N = Fintype.card (BalancedWord (I ∪ I') j) := div_mul_cancel₀ _ hNPos.ne'
  have hOneLePowMul : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div hNPos, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := UniformTranslateSampling.polynomial_sample_size_suffices hk hNPos hNLePow hOneLePowMul
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := UniformTranslateSampling.exists_uniform_product_cover_counts (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨BalancedWord.split h h', BalancedWord.split_injective h h' hJSubsetUnion⟩) (p := p) (by rw [card_map, card_univ, hPNEq])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← hPNEq, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hNPos.le
  · rw [← hPNEq, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hNPos.le
  · convert hg (a, a') using 4
    simp [BalancedWord.split]

end AuxiliaryTheory.PlanarValuation
