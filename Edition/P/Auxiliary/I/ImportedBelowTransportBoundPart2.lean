/- Reading edition
Defines when a value lies below a weighted functional after subtracting transport entropy
for every subgradient shift, proves additivity over scheme sums and the diagonal case, and
packages pairs into an additive submonoid.
-/

module

public import P.Auxiliary.S.SchemeClassMonoidModuloBasisChangePart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ConeCover

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {J : Functional BinaryIndex} {W : ℝ}

def ImportedBelow [Fintype ρ] [Fintype κ] (J : Functional BinaryIndex) (W : ℝ) (s : PathScheme BinaryIndex ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsSubgradient J s sh → IsTransport s.v sh w → r + transportEntropy s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem is_transport_sum_split_blocks (h : IsTransport (s.directSum s').v sh w) :
    IsTransport s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      IsTransport s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      transportEntropy (s.directSum s').v w = transportEntropy s.v w.toBlocks₁₁ + transportEntropy s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [transportEntropy, Fintype.sum_sum_type, h₁, h₂, PathScheme.directSum, PathScheme.glueWith, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (hAddRelation : IsSumAdditive I E J) (hs : s.IsStandard (Local2 I E))
  (hs' : s'.IsStandard (Local2 I E))
include hAddRelation hs hs'

theorem subgradient_sum_left (h : IsSubgradient J (s.directSum s') sh) : IsSubgradient J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [hAddRelation s s' hs hs', show (s.directSum s').withShifts (Sum.elim β s'.β) = (s.withShifts β).directSum s' from rfl,
    hAddRelation (s.withShifts β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, PathScheme.directSum, PathScheme.glueWith] at this
  beta_reduce
  linarith

theorem subgradient_sum_right (h : IsSubgradient J (s.directSum s') sh) : IsSubgradient J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [hAddRelation s s' hs hs', show (s.directSum s').withShifts (Sum.elim s.β β) = s.directSum (s'.withShifts β) from rfl,
    hAddRelation s (s'.withShifts β) hs hs'] at this
  simp [Fintype.sum_sum_type, PathScheme.directSum, PathScheme.glueWith] at this
  beta_reduce
  linarith

theorem ImportedBelow.directSum {r r' : ℝ} (h : ImportedBelow J W s r) (h' : ImportedBelow J W s' r') :
    ImportedBelow J W (s.directSum s') (r + r') := by
  intro sh w hShiftLe4 hw
  obtain ⟨h₁, h₂, hc⟩ := is_transport_sum_split_blocks hw
  have := h _ _ (subgradient_sum_left hAddRelation hs hs' hShiftLe4) h₁
  have := h' _ _ (subgradient_sum_right hAddRelation hs hs' hShiftLe4) h₂
  rw [hc, hAddRelation s s' hs hs', mul_add]
  linarith

end sum

theorem transport_entropy_identity [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : IsTransport (1 : Matrix ρ ρ ℤ) sh w) : transportEntropy (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem imported_below_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : IsDiagonalNormalized I E J) {x : ρ → PartitionPath BinaryIndex}
    (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ) : ImportedBelow J W (PathScheme.diagonal x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : transportEntropy (PathScheme.diagonal x β).v w = 0 := transport_entropy_identity hw
  simp [h0, hdiag x β hx]

theorem defect_entropy_bound_iff_imported {P : Finset ℕ} {Δ : ℕ → Functional BinaryIndex} : HasDefectEntropyBound I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme BinaryIndex ρ κ),
      s.IsStandard (Local2 I E) →
      ∀ r, ImportedBelow J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : PathScheme BinaryIndex ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hShiftLe4, hw, hc⟩ := h s hs ε hε
    have := hr sh w hShiftLe4 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hNonzero
    push_neg at hNonzero
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w hShiftLe4 hw => by
      have := hNonzero sh w hShiftLe4 hw
      rw [key] at this
      linarith
    linarith

def entropyBoundSubmonoid (hAddRelation : IsSumAdditive I E J) (hdiag : IsDiagonalNormalized I E J) (W : ℝ) :
    AddSubmonoid (SchemeClass I E × ℝ) where
  carrier := {x | ∃ a : FiniteLocalScheme I E, x.1 = weightLevelSet a.valid ∧ ImportedBelow J W a.s x.2}
  zero_mem' := ⟨⟨empty_scheme_standard⟩, rfl, by
    simpa [empty2] using imported_below_diagonal (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨is_standard_sum4 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, class_add_class],
      h.directSum hAddRelation a.valid b.valid h'⟩

end AuxiliaryTheory.PlanarValuation.ConeCover
