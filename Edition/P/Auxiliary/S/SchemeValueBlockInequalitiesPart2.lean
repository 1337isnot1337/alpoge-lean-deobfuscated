/- Reading edition
Proves weighted scheme values are invariant under injective reindexing and block
embeddings, subadditive in exponential form for sums, increase by log 2 when doubled, and
are monotone under adding off-diagonal blocks.
-/

module

public import P.Auxiliary.W.WeightedValueComparisonLemmasPart2
public import P.Auxiliary.S.SchemeLabeledTensorContextPart2
import P.Auxiliary.S.SchemeTensorSliceSupportPart3
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ}
  (φ : WeightedValuationBounds (SchemeVertex E))

abbrev weightedSchemeValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  φ.weightedValue (schemeTensor s I E j) (schemeWeights s I E j)

theorem exists_nonzero_scheme_coefficient {s : PathScheme BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (schemeLabeledTensor s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := CMFieldProperties2.nonempty_of_card_le2 hj
  exact ⟨(r, i, ω), by simpa [schemeLabeledTensor] using hi⟩

theorem schemeTensor_ne_zero {s : PathScheme BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : schemeTensor s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := exists_nonzero_scheme_coefficient (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (MatrixConstruction2.scheme_tensor_assignment r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem standard_matrix_ne_zero [DecidableEq ρ] [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop}
    (hs : s.IsStandard Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem weightedSchemeValue_zero_padding {s : PathScheme BinaryIndex ρ κ} {σ : PathScheme BinaryIndex ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (hWitness : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ σ I j = weightedSchemeValue φ s I j := by
  simp only [weightedSchemeValue, ← scheme_labeled_val_eq]
  refine .symm (LabeledTensor2.val_eq_of_zero_off_range φ (.inl false)
    (fun u : ρ × κ × CMFieldProperties2 I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (exists_nonzero_scheme_coefficient hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [schemeLabeledTensor] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [schemeLabeledTensor, hWitness]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [schemeLabeledTensor, schemeAssignment, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [schemeLabeledTensor, schemeAssignment, schemeWeights, hx, hβ]

def flattenFinEquiv (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    PathScheme BinaryIndex (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.directSum s').x, (s.directSum s').β⟩

theorem weightedSchemeValue_left_block {s : PathScheme BinaryIndex ρ κ} (s' : PathScheme BinaryIndex ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (flattenFinEquiv s s' s.v 0) I j = weightedSchemeValue φ s I j :=
  weightedSchemeValue_zero_padding φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [flattenFinEquiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem weightedSchemeValue_right_block (s : PathScheme BinaryIndex ρ κ) {s' : PathScheme BinaryIndex ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (flattenFinEquiv s s' 0 s'.v) I j = weightedSchemeValue φ s' I j :=
  weightedSchemeValue_zero_padding φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [flattenFinEquiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem schemeTensor_sum_eq_add_blocks (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') :
    schemeTensor (s.directSum s') I E j = schemeTensor (flattenFinEquiv s s' s.v 0) I E j + schemeTensor (flattenFinEquiv s s' 0 s'.v) I E j := by
  funext z
  simp only [schemeTensor, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      schemeAssignment (flattenFinEquiv s s' v v') I E j r i ω = schemeAssignment (s.directSum s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [flattenFinEquiv, PathScheme.directSum, PathScheme.glueWith]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem sum_matrix_ne_zero {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.directSum s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem exp_weightedSchemeValue_sum_le {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (weightedSchemeValue φ (s.directSum s') I j / φ.G) ≤
      Real.exp (weightedSchemeValue φ s I j / φ.G) + Real.exp (weightedSchemeValue φ s' I j / φ.G) := by
  have h := φ.exp_weighted_sum_le
    (fun b => bif b then schemeTensor (flattenFinEquiv s s' s.v 0) I E j else schemeTensor (flattenFinEquiv s s' 0 s'.v) I E j)
    (schemeWeights (s.directSum s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← schemeTensor_sum_eq_add_blocks] at h
  rw [← weightedSchemeValue_left_block φ s' hs hj, ← weightedSchemeValue_right_block φ s hs' hj]
  exact ((h (schemeTensor_ne_zero (sum_matrix_ne_zero (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem replicated_scheme_value {M : Type} [Fintype M] {S : Finset (SchemeVertex E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : PathScheme BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (replicateLabels ho m₀ (schemeLabeledTensor s I E j)).val φ (.inl false)
      (fun a => schemeWeights s I E j (.inl false) a.1) =
      weightedSchemeValue φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [val_replicateLabels φ ho m₀ (exists_nonzero_scheme_coefficient hs hj) (schemeWeights s I E j (.inl false)), scheme_labeled_val_eq]

theorem weightedSchemeValue_self_sum {s : PathScheme BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (s.directSum s) I j = weightedSchemeValue φ s I j + φ.g univ * Real.log 2 := by
  have h := replicated_scheme_value φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, weightedSchemeValue, ← scheme_labeled_val_eq]
  refine .symm (LabeledTensor2.val_eq_of_zero_off_range φ (.inl false)
    (fun p : (ρ × κ × CMFieldProperties2 I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((exists_nonzero_scheme_coefficient hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [schemeLabeledTensor, PathScheme.directSum, PathScheme.glueWith]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [schemeLabeledTensor, replicateLabels, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def gluingDegree : SchemeVertex E → SchemeAlphabet (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem weightedSchemeValue_sum_le_glue (s : PathScheme BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme BinaryIndex ρ' κ')
    (hs : (s.directSum s').v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (s.directSum s') I j ≤ weightedSchemeValue φ (s.glueWith u s') I j := by
  refine weightedValue_min_degree_le φ gluingDegree 1 (fun x hx => ?_) (fun x => ?_) (schemeTensor_ne_zero hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := MatrixConstruction2.exists_assignment_of_ne_zero hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, gluingDegree, schemeAssignment, PathScheme.glueWith]
  by_cases hx : ∃ r i ω, x = schemeAssignment (s.directSum s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [MatrixConstruction2.scheme_tensor_assignment, show schemeAssignment (s.directSum s') I E j r i ω =
      schemeAssignment (s.glueWith u s') I E j r i ω from rfl, MatrixConstruction2.scheme_tensor_assignment]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, gluingDegree, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  rw [show schemeTensor (s.glueWith u s') I E j x = 0 from ?_, show schemeTensor (s.directSum s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := MatrixConstruction2.exists_assignment_of_ne_zero h
    <;> exact hx ⟨r, i, ω, e⟩

end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
