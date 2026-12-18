/- Reading edition
Establishes structural laws for a normalized score from bounded valuation families,
including monotonicity, vanishing on empty rows, subadditivity under scheme sums, exact
doubling and invariance under admissible renamings.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
import P.Auxiliary.S.SchemeValueMatrixTransformsPart2
import P.Auxiliary.S.SchemeValueAsymptoticLemmasPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open SchemeValueInequalities PartitionTensorValues
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem Local2.move {x : PartitionPath BinaryIndex} (hx : Local2 I E x) {g : Equiv.Perm (Config BinaryIndex)}
    (hg : Renaming g I) :
    Local2 I E (x.move g) :=
  local_move hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem score_le_of_raw_score_le {φ : WeightedValuationBounds (SchemeVertex E)} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → weightedSchemeValue φ s' I j ≤ weightedSchemeValue φ s I j + c) :
    normalizedSchemeValue φ s' I j L ≤ normalizedSchemeValue φ s I j L + Fintype.card ρ * c := by
  unfold normalizedSchemeValue
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [weightedSchemeValue] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem score_eq_of_raw_score_eq {φ : WeightedValuationBounds (SchemeVertex E)} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → weightedSchemeValue φ s' I j = weightedSchemeValue φ s I j) :
    normalizedSchemeValue φ s' I j L = normalizedSchemeValue φ s I j L := by
  unfold normalizedSchemeValue
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem raw_score_eq_normalized_score_add [Nonempty ρ] (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (j : ℕ) (L : ℝ) :
    weightedSchemeValue φ s I j =
    normalizedSchemeValue φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + logBalancedWordCount I j) := by
  rw [normalizedSchemeValue, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : BoundedValuationFamily F I E)

private theorem BoundedValuationFamily.q_eq_zero_of_empty_rows [IsEmpty ρ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    Φ.q s = 0 :=
  limit_eq_of_eventually_eq (Φ.tendsto_score_q hs) tendsto_const_nhds (.of_forall fun _ => by simp [normalizedSchemeValue])

private theorem BoundedValuationFamily.q_sum_of_empty_rows {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
    (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.directSum s') = Φ.q s + Φ.q s' := by
  have hss := is_standard_sum3 hs hs'
  rcases h with hρ | hρ
  · have hWitness : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.q_eq_zero_of_empty_rows hs, zero_add]
    refine limit_eq_of_eventually_eq (Φ.tendsto_score_q hss) (Φ.tendsto_score_q hs') ?_
    filter_upwards [eventually_pos_and_level_ge #I] with p hp
    refine score_eq_of_raw_score_eq (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← weightedSchemeValue_right_block _ s (standard_matrix_ne_zero hs') hp.2, ← hWitness]
    rfl
  · have hWitness : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.q_eq_zero_of_empty_rows hs', add_zero]
    refine limit_eq_of_eventually_eq (Φ.tendsto_score_q hss) (Φ.tendsto_score_q hs) ?_
    filter_upwards [eventually_pos_and_level_ge #I] with p hp
    refine score_eq_of_raw_score_eq (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← weightedSchemeValue_left_block _ s' (standard_matrix_ne_zero hs) hp.2, ← hWitness]
    rfl

end aux

namespace BoundedValuationFamily
variable (Φ : BoundedValuationFamily F I E)

theorem q_mono : IsSchemeMonotone I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' hWitness hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.q_eq_zero_of_empty_rows hs', Φ.q_eq_zero_of_empty_rows hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := exists_g_subset_variance_bound Φ (positive_labels_of_standard_local hs)
  refine limit_le_of_vanishing_errors (Φ.tendsto_score_q hs') (Φ.tendsto_score_q hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [eventually_pos_and_level_ge #I] with n hp
  have := score_le_of_raw_score_le (L := n.1) hc fun _ =>
    scheme_value_le_of_matrix_transform (Φ.Φ n) p q hWitness hq (standard_matrix_ne_zero hs) (standard_matrix_ne_zero hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem q_glue_mono : IsGlueMonotone I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine limit_le_of_vanishing_errors (Φ.tendsto_score_q (is_standard_sum3 hs hs')) (Φ.tendsto_score_q hb) 0 0 ?_
  filter_upwards [eventually_pos_and_level_ge #I] with p hp
  have := score_le_of_raw_score_le (c := 0) (L := p.1) rfl fun _ =>
    (weightedSchemeValue_sum_le_glue (Φ.Φ p) s u s' (standard_matrix_ne_zero (is_standard_sum3 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem q_renaming_invariant : IsRenamingInvariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.mapPaths (PartitionPath.move g)).IsStandard (Local2 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine limit_eq_of_eventually_eq (Φ.tendsto_score_q (is_standard_sum3 hm hs')) (Φ.tendsto_score_q (is_standard_sum3 hs hs')) ?_
  filter_upwards [eventually_pos_and_level_ge #I] with p hp
  refine score_eq_of_raw_score_eq rfl fun hn => scheme_value_sum_rename_left _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (standard_matrix_ne_zero hs), .inr (standard_matrix_ne_zero hs')]

theorem q_sum_subadditive : IsSumSubadditive I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.q_sum_of_empty_rows hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with hRhoCase | hRhoCase
  · exact (Φ.q_sum_of_empty_rows hs hs' (.inr hRhoCase)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := exists_G_variance_bounds Φ (positive_labels_of_standard_local hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine limit_le_of_vanishing_errors (Φ.tendsto_score_q (is_standard_sum3 hs hs'))
    ((Φ.tendsto_score_q hs).add (Φ.tendsto_score_q hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_pos_and_level_ge #I, hK, hK', tendsto_fst_nat_cast_at_top.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hGProperty, hSecondCondition⟩ := hC p hp.1
  have hExp :=
    exp_weightedSchemeValue_sum_le (Φ.Φ p) (standard_matrix_ne_zero hs) (standard_matrix_ne_zero hs') hp.2 (hL.trans_le hGProperty)
  rw [raw_score_eq_normalized_score_add _ s _ p.1, raw_score_eq_normalized_score_add _ s' _ p.1] at hExp
  have key := additive_bound_of_exp_sum hL hGProperty hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) hExp
  dsimp only [weightedSchemeValue] at key
  rw [normalizedSchemeValue, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 hSecondCondition)]

theorem q_doubling : IsDoubling I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.q_sum_subadditive s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.q_sum_of_empty_rows hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := exists_G_variance_bounds Φ (positive_labels_of_standard_local hs)
  refine limit_le_of_vanishing_errors ((Φ.tendsto_score_q hs).const_mul 2) (Φ.tendsto_score_q (is_standard_sum3 hs hs)) 0 0 ?_
  filter_upwards [eventually_pos_and_level_ge #I] with p hp
  have hd := weightedSchemeValue_self_sum (Φ.Φ p) (standard_matrix_ne_zero hs) hp.2
  rw [g_univ_eq_G Φ hp.1] at hd
  dsimp only [weightedSchemeValue] at hd
  rw [normalizedSchemeValue, normalizedSchemeValue, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem q_column_scale_invariant {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : IsColumnScaleInvariant I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine limit_eq_of_eventually_eq (Φ.tendsto_score_q hs') (Φ.tendsto_score_q hs) ?_
  filter_upwards [eventually_pos_and_level_ge #I] with p hp
  refine score_eq_of_raw_score_eq rfl fun _ => scheme_value_scale_column _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (standard_matrix_ne_zero hs) (standard_matrix_ne_zero hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end BoundedValuationFamily
end AuxiliaryTheory.PlanarValuation
