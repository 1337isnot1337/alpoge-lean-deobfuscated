/- Reading edition
Shows flatness of admissible sequences is preserved under lattice join and meet with zero
join defect, and bounds the join defect by level differences combined with depth-weighted
local contributions.
-/

module

public import P.Auxiliary.W.WeightedShiftedRelationEstimates
public import P.Auxiliary.H.HeightModelLevelPointEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}
variable {w w' Θ : S.X}

theorem AdmissibleSubspaceSequence.nonpos_of_top (h : S.AdmissibleSubspaceSequence T) (hz : S.exists_geometric_base_change.Top (P₀ R) z) : S.adjustedDegree z T ≤ 0 := by
  unfold adjustedDegree basePairing; linarith [hz (S.valClosure T), h.D_le_neg_degree]

theorem IsFlatAt.sup_inf_and_defect_eq_zero (hz : S.exists_geometric_base_change.Top (P₀ R) z) (h : S.IsFlatAt z T) (h' : S.IsFlatAt z T') :
    S.IsFlatAt z (T ⊔ T') ∧ S.IsFlatAt z (T ⊓ T') ∧ S.joinDefect T T' = 0 := by
  have hs := h.1.adjustedDegree_supermodular h'.1 z
  have h₁ := (h.1.sup2 h'.1).nonpos_of_top hz
  have h₂ := (h.1.inf2 h'.1).nonpos_of_top hz
  have h₃ := h.1.joinDefect_nonneg h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.sup2 h'.1, by linarith⟩, ⟨h.1.inf2 h'.1, by linarith⟩, by linarith⟩

theorem is_flat_at_iff_of_nu_eq (e : S.exists_geometric_base_change.ν (P₀ R) w = S.exists_geometric_base_change.ν (P₀ R) w') :
    S.IsFlatAt w T ↔ S.IsFlatAt w' T := by
  unfold IsFlatAt adjustedDegree basePairing; rw [e]

theorem join_defect_le_step_gap_mul_rel (hw : S.exists_geometric_base_change.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ GramCone.pairing2 w Θ)
    (r : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w Θ) (r' : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.IsFlatAt w' T) (h' : S.IsFlatAt w T') {c₀ c₁ : ℝ} (lo : S.weightLevelSet T ≤ (S.copyIndex Θ).step c₀)
    (hi' : (S.weightLevelSet T ⊔ S.weightLevelSet T') ⊓ (S.copyIndex Θ).step c₁ ≤ S.weightLevelSet T') :
    S.joinDefect T T' ≤ (c₁ - c₀) * rel (S.weightLevelSet T) (S.weightLevelSet T') := by
  obtain ⟨hInit, hSpec⟩ := inf_u0_withinBounds_and_depth (R := R)
  have up : ∀ {V : S.SubmoduleSequence}, S.AdmissibleSubspaceSequence V → S.adjustedDegree (w ⊞ Θ) V ≤ GramCone.pairing2 (S.valClosure V) Θ := fun {V} hV => by
    unfold adjustedDegree basePairing; linarith [HeightModel.Top.model_integral_le_pow hInit hSpec hw hD hi (S.valClosure V), hV.D_le_neg_degree]
  have hTransfer : ∀ {z V}, S.IsFlatAt z V → S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) z Θ →
      GramCone.pairing2 (S.valClosure V) Θ ≤ S.adjustedDegree (z ⊞ Θ) V := fun {z V} hV hControl5 => by
    have := hV.2; unfold adjustedDegree basePairing at this ⊢; linarith [hControl5 (S.valClosure V)]
  have hGramLe := hTransfer h r'
  rw [e, h.1.gram_eq_indicator_gram_copy] at hGramLe
  have hGramLeSymm := hTransfer h' r
  rw [h'.1.gram_eq_indicator_gram_copy] at hGramLeSymm
  have us := up (h.1.sup2 h'.1)
  rw [(h.1.sup2 h'.1).gram_eq_indicator_gram_copy, S.class_sup] at us
  have hUpBound := up (h.1.inf2 h'.1)
  rw [(h.1.inf2 h'.1).gram_eq_indicator_gram_copy, S.class_inf] at hUpBound
  have a₁ := Filtration2.gram_diff_le_of_inf_step_le (le_sup_right : S.weightLevelSet T' ≤ S.weightLevelSet T ⊔ S.weightLevelSet T') hi'
  have a₀ : c₀ * rel (S.weightLevelSet T) (S.weightLevelSet T') ≤ _ - _ := Filtration2.le_gram_diff_of_le_step inf_le_left lo
  have := ValuedLattice.val_sup_add_val_inf2 (S.weightLevelSet T) (S.weightLevelSet T')
  rw [show val (S.weightLevelSet T ⊔ S.weightLevelSet T') - val (S.weightLevelSet T') = rel (S.weightLevelSet T) (S.weightLevelSet T') by
    unfold rel; linarith] at a₁
  linarith [h.1.adjustedDegree_supermodular h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.weightLevelSet T) (S.weightLevelSet T'))]

theorem hFiniteEstimate (hw : S.exists_geometric_base_change.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ GramCone.pairing2 w Θ)
    (r : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w Θ) (r' : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.IsFlatAt w' T) (h' : S.IsFlatAt w T') {c₀ c₁ : ℝ} (lo : S.weightLevelSet T ≤ (S.copyIndex Θ).step c₀)
    (hi' : (S.weightLevelSet T ⊔ S.weightLevelSet T') ⊓ (S.copyIndex Θ).step c₁ ≤ S.weightLevelSet T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) :
    (∑ f, (Place2.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.weightLevelSet T) (S.weightLevelSet T') ≤
      ∑ f, S.residueCount (u f) (g f) T T' := by
  have h₂ := h.1.sum_disjoint_limLocalRel_gap_le h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [join_defect_le_step_gap_mul_rel hw hD hi r r' e h h' lo hi']

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
