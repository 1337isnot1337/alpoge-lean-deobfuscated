/- Reading edition
Establishes closure of flat pairs under joins and meets, then bounds the join defect and
derives a weighted residue count inequality under filtration step constraints.
-/

module

public import P.Auxiliary.L.LocalRelativeDefectAndLimitBounds
public import P.Auxiliary.H.HeightModelRaysAndLevelInvariance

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
  have h₁ : S.basePairing (S.valClosure T) z ≤ S.D (S.valClosure T) := hz _
  have h₂ := h.D_le_neg_degree
  rw [adjustedDegree]
  linarith

theorem IsFlatAt.sup_inf_and_defect_eq_zero (hz : S.exists_geometric_base_change.Top (P₀ R) z) (h : S.IsFlatAt z T) (h' : S.IsFlatAt z T') :
    S.IsFlatAt z (T ⊔ T') ∧ S.IsFlatAt z (T ⊓ T') ∧ S.joinDefect T T' = 0 := by
  have h₁ := h.1.adjustedDegree_supermodular h'.1 z
  have h₂ := (h.1.sup2 h'.1).nonpos_of_top hz
  have h₃ := (h.1.inf2 h'.1).nonpos_of_top hz
  have h₄ := h.1.joinDefect_nonneg h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.sup2 h'.1, by linarith⟩, ⟨h.1.inf2 h'.1, by linarith⟩, by linarith⟩

theorem is_flat_at_iff_of_nu_eq (e : S.exists_geometric_base_change.ν (P₀ R) w = S.exists_geometric_base_change.ν (P₀ R) w') : S.IsFlatAt w T ↔ S.IsFlatAt w' T := by
  unfold IsFlatAt adjustedDegree basePairing
  rw [e]

theorem join_defect_le_step_gap_mul_rel (hw : S.exists_geometric_base_change.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ GramCone.pairing2 w Θ)
    (r : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w Θ) (r' : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.IsFlatAt w' T)
    (h' : S.IsFlatAt w T') {c₀ c₁ : ℝ} (lo : S.weightLevelSet T ≤ (S.copyIndex Θ).step c₀)
    (hi' : (S.weightLevelSet T ⊔ S.weightLevelSet T') ⊓ (S.copyIndex Θ).step c₁ ≤ S.weightLevelSet T') :
    S.joinDefect T T' ≤ (c₁ - c₀) * rel (S.weightLevelSet T) (S.weightLevelSet T') := by
  have up : ∀ {V : S.SubmoduleSequence}, S.AdmissibleSubspaceSequence V → S.adjustedDegree (w ⊞ Θ) V ≤ MetricCone.pairing2 (Filtration2.indicator2 (S.weightLevelSet V)) (S.copyIndex Θ) := fun {V} hV => by
    have h₁ : S.basePairing (S.valClosure V) (w ⊞ Θ) ≤ S.D (S.valClosure V) + GramCone.pairing2 (S.valClosure V) Θ :=
      hw.model_integral_le_pow inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2 hD hi (S.valClosure V)
    have h₂ := hV.D_le_neg_degree
    rw [adjustedDegree, ← hV.gram_eq_indicator_gram_copy]
    linarith
  have low : ∀ {v : S.X} {V : S.SubmoduleSequence}, S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) v Θ → S.IsFlatAt v V →
      MetricCone.pairing2 (Filtration2.indicator2 (S.weightLevelSet V)) (S.copyIndex Θ) ≤ S.adjustedDegree (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.basePairing (S.valClosure V) v + GramCone.pairing2 (S.valClosure V) Θ ≤ S.basePairing (S.valClosure V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [adjustedDegree] at h₂ ⊢
    rw [← hV.1.gram_eq_indicator_gram_copy]
    linarith
  have h₁ := h.1.adjustedDegree_supermodular h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.sup2 h'.1)
  have h₃ := up (h.1.inf2 h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := Filtration2.gram_diff_le_of_inf_step_le le_sup_right hi'
  have h₇ := Filtration2.le_gram_diff_of_le_step (inf_le_left (b := S.weightLevelSet T')) lo
  rw [e] at h₄
  rw [class_sup] at h₂
  rw [class_inf] at h₃
  rw [← rel_eq_val_sup_sub] at h₆
  rw [← rel] at h₇
  linarith

theorem hFiniteEstimate (hw : S.exists_geometric_base_change.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ GramCone.pairing2 w Θ)
    (r : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w Θ) (r' : S.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.IsFlatAt w' T)
    (h' : S.IsFlatAt w T') {c₀ c₁ : ℝ} (lo : S.weightLevelSet T ≤ (S.copyIndex Θ).step c₀)
    (hi' : (S.weightLevelSet T ⊔ S.weightLevelSet T') ⊓ (S.copyIndex Θ).step c₁ ≤ S.weightLevelSet T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) :
    (∑ f, (Place2.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.weightLevelSet T) (S.weightLevelSet T') ≤ ∑ f, S.residueCount (u f) (g f) T T' := by
  have h₁ := join_defect_le_step_gap_mul_rel hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.sum_disjoint_limLocalRel_gap_le h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
