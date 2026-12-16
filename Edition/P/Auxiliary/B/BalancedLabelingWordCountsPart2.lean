/- Reading edition
Studies balanced labelings of dyadic positions, proving restriction splitting is
injective, logarithmic word counts are approximately additive over disjoint index sets,
and a near-uniform covering by permutation pairs exists.
-/

module

public import P.Auxiliary.B.BalancedWordClassCountingPart2
import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
import P.Auxiliary.A.AgreementSetoidsAndRenamings
import P.Auxiliary.R.RandomTranslateOrbitConcentration

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {I I' J : Finset BinaryIndex} {j : ℕ}

def CMFieldProperties2.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties2 J j) : CMFieldProperties2 I j × CMFieldProperties2 I' j :=
  (ω.upper_companion h, ω.upper_companion h')

theorem CMFieldProperties2.split_injective (h : I ⊆ J) (h' : I' ⊆ J) (hIndexJ : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties2.split h h' : CMFieldProperties2 J j → _) := by
  intro ω ω' e
  simp only [CMFieldProperties2.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hIndexJ n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem CMFieldProperties2.class_word_eq_iff {Y : ConfigPartition BinaryIndex} {ω ω' : CMFieldProperties2 I j} :
    ω.component2 Y = ω'.component2 Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties2.component2, weightLevelSet, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem CMFieldProperties2.shifted_step_inf_eq_iff (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I')
    (ω ω' : CMFieldProperties2 J j) :
    ω.component2 (Y ⊓ Y') = ω'.component2 (Y ⊓ Y') ↔
      (ω.upper_companion h).component2 Y = (ω'.upper_companion h).component2 Y ∧ (ω.upper_companion h').component2 Y' = (ω'.upper_companion h').component2 Y' := by
  rw [← CMFieldProperties2.class_word_eq_iff_restrict h hY, ← CMFieldProperties2.class_word_eq_iff_restrict h' hY']
  simp only [CMFieldProperties2.class_word_eq_iff, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem card_image_inf_le_mul (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I)
    (hY' : Y'.DependsOnlyOn I') :
    #(univ.image (CMFieldProperties2.component2 (Y ⊓ Y') : CMFieldProperties2 J j → ClassWord J j)) ≤
      #(univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j)) *
        #(univ.image (CMFieldProperties2.component2 Y' : CMFieldProperties2 I' j → ClassWord I' j)) := by
  let P := fun ω : CMFieldProperties2 J j => ((ω.upper_companion h).component2 Y, (ω.upper_companion h').component2 Y')
  have hP : Function.FactorsThrough (CMFieldProperties2.component2 (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (CMFieldProperties2.shifted_step_inf_eq_iff h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (CMFieldProperties2.component2 (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem card_shifted_step_image_pos (hj : #I ≤ j) (Y : ConfigPartition BinaryIndex) :
    (0 : ℝ) < #(univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j)) := by
  obtain ⟨ω⟩ := CMFieldProperties2.nonempty_of_card_le2 hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem log_image_inf_bounds (I I' : Finset BinaryIndex) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConfigPartition BinaryIndex, Y.DependsOnlyOn I → Y'.DependsOnlyOn I' →
      logClassWordCount (Y ⊓ Y') (I ∪ I') j ≤ logClassWordCount Y I j + logClassWordCount Y' I' j ∧
      logClassWordCount Y I j + logClassWordCount Y' I' j ≤ logClassWordCount (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := log_count_entropy_error_bound I
  obtain ⟨C₂, h₂⟩ := log_count_entropy_error_bound I'
  obtain ⟨C₃, h₃⟩ := log_count_entropy_error_bound (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j hIndexJ Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans hIndexJ
  have hI' := (card_le_card subset_union_right).trans hIndexJ
  refine ⟨?_, ?_⟩
  · have := card_image_inf_le_mul (j := j) subset_union_left subset_union_right hY hY'
    unfold logClassWordCount
    rw [← Real.log_mul (card_shifted_step_image_pos hI Y).ne' (card_shifted_step_image_pos hI' Y').ne']
    exact Real.log_le_log (card_shifted_step_image_pos hIndexJ _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j hIndexJ)
    rw [entropy_inf_of_disjoint_support hd hY hY', mul_add] at a₃
    linarith

private theorem log_image_agree_on_eq_log_card : logClassWordCount (agreeOn I) I j = logBalancedWordCount I j := by
  have inj : Function.Injective (CMFieldProperties2.component2 (agreeOn I) : CMFieldProperties2 I j → ClassWord I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => extend2 I (ω.1 i) n) = fun n : I => extend2 I (ω'.1 i) n :=
      CMFieldProperties2.class_word_eq_iff.1 e i
    simpa [extend2] using congrFun e' n
  rw [logClassWordCount, logBalancedWordCount, card_image_of_injective _ inj, card_univ]

private theorem log_image_le_log_card (hj : #I ≤ j) (Y : ConfigPartition BinaryIndex) : logClassWordCount Y I j ≤ logBalancedWordCount I j :=
  Real.log_le_log (card_shifted_step_image_pos hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem balanced_word_card_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties2 I j) := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  exact_mod_cast Fintype.card_pos

private theorem balanced_word_card_le_pow : Fintype.card (CMFieldProperties2 I j) ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties2 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_mul_le_pow_mul_union_card (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties2 I j) * Fintype.card (CMFieldProperties2 I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (CMFieldProperties2 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hIndexJ : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hIndexJ
  have hI' := (card_le_card subset_union_right).trans hIndexJ
  have key := (hC j hIndexJ (agreeOn I) (agreeOn I') le_rfl le_rfl).2
  rw [log_image_agree_on_eq_log_card, log_image_agree_on_eq_log_card] at key
  have hle := log_image_le_log_card hIndexJ (agreeOn I ⊓ agreeOn I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hCJSuccLe : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := balanced_word_card_pos hIndexJ
  rw [← Real.log_le_log_iff (mul_pos (balanced_word_card_pos hI) (balanced_word_card_pos hI')) (by positivity),
    Real.log_mul (balanced_word_card_pos hI).ne' (balanced_word_card_pos hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold logBalancedWordCount at key hle
  linarith

open Classical in
theorem exists_nearly_uniform_split_cover (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (hIndexJ : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties2 J j) ≤
        lo * (Fintype.card (CMFieldProperties2 I j) * Fintype.card (CMFieldProperties2 I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties2 I j) * Fintype.card (CMFieldProperties2 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties2 J j) ∧
      ∀ (a : CMFieldProperties2 I j) (a' : CMFieldProperties2 I' j),
        #{c | ∃ ω : CMFieldProperties2 J j, ((g c).1 • ω.upper_companion h, (g c).2 • ω.upper_companion h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm hIndexJ (union_subset h h')
  obtain ⟨c, hc⟩ := card_mul_le_pow_mul_union_card hd
  set D := Fintype.card (BinaryAssignment I) * Fintype.card (BinaryAssignment I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hCardUnionLe : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hCardUnionLe
  have hI' := (card_le_card subset_union_right).trans hCardUnionLe
  have hW := balanced_word_card_pos hCardUnionLe
  set N : ℝ := Fintype.card (CMFieldProperties2 I j) * Fintype.card (CMFieldProperties2 I' j)
  have hN : 0 < N := mul_pos (balanced_word_card_pos hI) (balanced_word_card_pos hI')
  set p : ℝ := Fintype.card (CMFieldProperties2 (I ∪ I') j) / N
  have hpMulNEqCard : p * N = Fintype.card (CMFieldProperties2 (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hNLeDPow : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (balanced_word_card_le_pow (I := I) (j := j))
      (balanced_word_card_le_pow (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := ProductCover.polynomial_sample_size_suffices hk hN hNLeDPow hp
  push_cast at hm
  obtain ⟨g, hg⟩ := ProductCover.exists_uniform_product_cover_counts (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties2.split h h', CMFieldProperties2.split_injective h h' hIndexJ⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact hpMulNEqCard) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have hqPos : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) hqPos), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← hpMulNEqCard]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) hqPos.le)) hN.le
      _ = _ := by rw [hq, ← hpMulNEqCard]; ring
  · simpa [CMFieldProperties2.split] using hg (a, a')

end AuxiliaryTheory.PlanarValuation
