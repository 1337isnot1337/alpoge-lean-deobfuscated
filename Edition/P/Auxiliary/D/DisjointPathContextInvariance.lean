/- Reading edition
Proves IsContextInvariant I E Φ.q by applying exists_disjoint_path_value_error to
x' and zeroPath on normalizedSchemeValue, then passing to the ultrafilter limit.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
public import P.Auxiliary.B.BalancedWordSplittingAndCounting
import P.Auxiliary.S.SchemeSumTensorReduction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section context
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem is_standard_sum {Q : PartitionPath BinaryIndex → Prop} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard Q)
    (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

private theorem local_zero_path (hE : ∀ a ∈ E, 0 < a) : Local2 I E PartitionPath.zeroPath :=
  ⟨⟨⟨∅, PartitionPathRenaming.supported_zero⟩, fun t ht => by rw [PartitionPathRenaming.zero_path_apply, ite_eq_left ht]⟩,
    PartitionPathRenaming.adapted_mono PartitionPathRenaming.supported_zero (empty_subset _), hE, fun s t hs hst _ => by
      rw [PartitionPathRenaming.zero_path_apply, PartitionPathRenaming.zero_path_apply, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem add_zero_path_eq_self (x : PartitionPath BinaryIndex) : x.add PartitionPath.zeroPath = x := funext fun t => by
  rw [PartitionPath.add, PartitionPathRenaming.zero_path_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem BoundedValuationFamily.has_planar_support_weights (Φ : BoundedValuationFamily F I E) (p : ℕ × ℕ) : HasPlanarSupportWeights (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.labelRestriction p S).trans (F.g_eq_half_support_integral _)

private theorem BoundedValuationFamily.tendsto_context_score_sub_zero {I₁ I₂ : Finset BinaryIndex} (hd : Disjoint I₁ I₂) (Φ : BoundedValuationFamily F (I₁ ∪ I₂) E)
    {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard (Local2 (I₁ ∪ I₂) E)) (hs' : s'.IsStandard (Local2 (I₁ ∪ I₂) E))
    (h : s.AllPathsAdaptedTo I₁) {x' x'' : PartitionPath BinaryIndex} (hx' : Local2 (I₁ ∪ I₂) E x') (h' : x'.AdaptedTo I₂)
    (hx'' : Local2 (I₁ ∪ I₂) E x'') (h'' : x''.AdaptedTo I₂) :
    Tendsto (fun p : ℕ × ℕ => normalizedSchemeValue (Φ.Φ p) ((s.mapPaths fun x => x.add x').directSum s') (I₁ ∪ I₂) p.2 p.1 -
      normalizedSchemeValue (Φ.Φ p) ((s.mapPaths fun x => x.add x'').directSum s') (I₁ ∪ I₂) p.2 p.1) scaleLevelFilter (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [normalizedSchemeValue, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := exists_disjoint_path_value_error (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exists_disjoint_path_value_error (ρ := ρ) hd hs.1 hx'' h h''
  have hScaledSumCompare := ((comparison_error_tendsto_zero K₁ K₁').add (comparison_error_tendsto_zero K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hScaledSumCompare
  refine squeeze_zero_norm' ((eventually_pos_and_level_ge (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) hScaledSumCompare
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have hExistsNonzeroOrCoeff : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (BalancedWord.nonempty_of_card_le2 hj').some), by simp [schemeLabeledTensor, hi]⟩
  have e₁ := h₁ p.2 p.1 (schemeSumContext (Φ.Φ p) s.v s' _ p.2 hExistsNonzeroOrCoeff) s.β hj (by exact_mod_cast hL) (Φ.has_planar_support_weights p)
  have e₂ := h₂ p.2 p.1 (schemeSumContext (Φ.Φ p) s.v s' _ p.2 hExistsNonzeroOrCoeff) s.β hj (by exact_mod_cast hL) (Φ.has_planar_support_weights p)
  rw [normalizedSchemeValue, normalizedSchemeValue, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    scheme_sum_value_eq_relation_value _ (s.mapPaths _) s' hj' hExistsNonzeroOrCoeff, scheme_sum_value_eq_relation_value _ (s.mapPaths _) s' hj' hExistsNonzeroOrCoeff]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem BoundedValuationFamily.q_context_invariant (Φ : BoundedValuationFamily F I E) : IsContextInvariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_context_score_sub_zero hd' hs hs' (fun i => PartitionPathRenaming.adapted_mono (h i) hI') hx' h' (local_zero_path hx'.2.2.1)
    (PartitionPathRenaming.adapted_mono PartitionPathRenaming.supported_zero (empty_subset _))
  have hMapPathsAddZero : (s.mapPaths fun x => x.add PartitionPath.zeroPath) = s := by simp only [add_zero_path_eq_self, PathScheme.mapPaths]
  have hMapPathsAddMem : (s.mapPaths fun x => x.add x').IsStandard (Local2 (I' ∪ I₂) E) := ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  rw [hMapPathsAddZero] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_score_q (is_standard_sum hMapPathsAddMem hs')).sub (Φ.tendsto_score_q (is_standard_sum hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end AuxiliaryTheory.PlanarValuation
