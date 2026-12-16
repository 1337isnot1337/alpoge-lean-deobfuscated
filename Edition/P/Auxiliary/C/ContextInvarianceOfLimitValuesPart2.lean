/- Reading edition
Shows that limit functionals of bounded valuation families are unchanged by adding a
context path supported on a disjoint index set, using closure of standardness under sums
and vanishing difference limits.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
public import P.Auxiliary.B.BalancedLabelingWordCountsPart2
import P.Auxiliary.S.SchemeLabeledTensorContextPart2
import P.Auxiliary.S.SchemeValueAsymptoticLemmasPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section context
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem sum_scheme_preserves_path_predicate {Q : PartitionPath BinaryIndex → Prop} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
    (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q :=
  SchemeValueInequalities.is_standard_sum3 hs hs'

private theorem local_top_path (hE : ∀ a ∈ E, 0 < a) : Local2 I E PartitionPath.zeroPath :=
  ⟨⟨⟨∅, PartitionPathRenaming.topPath_adapted⟩, fun t ht => by simp [PartitionPathRenaming.top_path_apply, ht]⟩,
    PartitionPathRenaming.mono8 PartitionPathRenaming.topPath_adapted (empty_subset I), hE,
    fun s t hs hst _ => by simp [PartitionPathRenaming.top_path_apply, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem add_top_path_eq_self (x : PartitionPath BinaryIndex) : x.add PartitionPath.zeroPath = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [PartitionPath.add, PartitionPathRenaming.top_path_apply, ht]

private theorem BoundedValuationFamily.subset_growth_eq_half_support (Φ : BoundedValuationFamily F I E) (p : ℕ × ℕ) : HasPlanarSupportWeights (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.gEq p S).trans (F.g_eq_half_support_integral _)

private theorem BoundedValuationFamily.tendsto_context_score_sub_zero {I₁ I₂ : Finset BinaryIndex} (hd : Disjoint I₁ I₂)
    (Φ : BoundedValuationFamily F (I₁ ∪ I₂) E) {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
    (hs : s.IsStandard (Local2 (I₁ ∪ I₂) E)) (hs' : s'.IsStandard (Local2 (I₁ ∪ I₂) E))
    (h : s.AllPathsAdaptedTo I₁) {x' x'' : PartitionPath BinaryIndex} (hx' : Local2 (I₁ ∪ I₂) E x') (h' : x'.AdaptedTo I₂)
    (hx'' : Local2 (I₁ ∪ I₂) E x'') (h'' : x''.AdaptedTo I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      normalizedSchemeValue (Φ.Φ p) ((s.mapPaths fun x => x.add x').directSum s') (I₁ ∪ I₂) p.2 p.1 -
      normalizedSchemeValue (Φ.Φ p) ((s.mapPaths fun x => x.add x'').directSum s') (I₁ ∪ I₂) p.2 p.1)
      slope_one_ingredients (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [normalizedSchemeValue]
  have hNonzeroAfterUnion : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties2.nonempty_of_card_le2 hj).some), by simp [schemeLabeledTensor, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := exists_disjoint_path_value_error (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exists_disjoint_path_value_error (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((comparison_error_tendsto_zero K₁ K₁').add (comparison_error_tendsto_zero K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_pos_and_level_ge (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (scheme_sum_value_eq_relation_value _ (s.mapPaths fun x => x.add x') s' hj' (hNonzeroAfterUnion _ hj'))
    (scheme_sum_value_eq_relation_value _ (s.mapPaths fun x => x.add x'') s' hj' (hNonzeroAfterUnion _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.subset_growth_eq_half_support p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.subset_growth_eq_half_support p))

end context

theorem BoundedValuationFamily.q_context_invariant (Φ : BoundedValuationFamily F I E) : IsContextInvariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.mapPaths (fun x => x.add PartitionPath.zeroPath) = s := by
    cases s
    simp [PathScheme.mapPaths, add_top_path_eq_self]
  have hTranslatedCondition : (s.mapPaths fun x => x.add x').IsStandard (Local2 (K ∪ I₂) E) :=
    ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  have t := Φ.tendsto_context_score_sub_zero hK hs hs' (fun i => PartitionPathRenaming.mono8 (h i) hK') hx' h'
    (local_top_path hx'.2.2.1) (PartitionPathRenaming.mono8 PartitionPathRenaming.topPath_adapted (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_score_q (sum_scheme_preserves_path_predicate hTranslatedCondition hs')).sub
    (Φ.tendsto_score_q (sum_scheme_preserves_path_predicate hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end AuxiliaryTheory.PlanarValuation
