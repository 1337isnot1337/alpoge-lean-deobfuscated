/- Reading edition
For nonzero schemes (#I ≤ j), weightedSchemeValue survives zero padding, adds φ.g univ
* log 2 on s.directSum s, rises weakly on gluing, and has an exp sum bound if 0 < φ.G.
-/

module

public import P.Auxiliary.W.WeightedTensorValueTransformations
public import P.Auxiliary.S.SchemeSumTensorReduction
import P.Auxiliary.S.SchemeTensorSliceSupport
import P.Auxiliary.W.WeightedValuationBoundsByAmplification

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}
  (φ : WeightedValuationBounds (SchemeVertex E))

abbrev weightedSchemeValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  φ.weightedValue (schemeTensor s I E j) (schemeWeights s I E j)

theorem exists_nonzero_scheme_coefficient {s : PathScheme BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (schemeLabeledTensor s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (BalancedWord.nonempty_of_card_le2 hj).some), Int.cast_ne_zero.2 hi⟩

theorem schemeTensor_ne_zero {s : PathScheme BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : schemeTensor s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := exists_nonzero_scheme_coefficient (E := E) h hj
  exact Function.ne_iff.2 ⟨schemeAssignment s I E j r i ω, (SchemeSliceEstimates.scheme_tensor_assignment r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem standard_matrix_ne_zero [DecidableEq ρ] [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem weightedSchemeValue_zero_padding {s : PathScheme BinaryIndex ρ κ} {σ : PathScheme BinaryIndex ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (hWitness : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : weightedSchemeValue φ σ I j = weightedSchemeValue φ s I j := by
  rw [weightedSchemeValue, weightedSchemeValue, ← scheme_labeled_val_eq, ← scheme_labeled_val_eq]
  refine (LabeledTensor2.val_eq_of_zero_off_range (N := schemeLabeledTensor σ I E j) (N' := schemeLabeledTensor s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (hWitness _ _)) ?_ (exists_nonzero_scheme_coefficient hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra hNonzero
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 hNonzero)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [schemeLabeledTensor, schemeAssignment, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [schemeLabeledTensor, schemeAssignment, schemeWeights, hx, hβ]

def blockDiagScheme (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    PathScheme BinaryIndex (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.directSum s').x, (s.directSum s').β⟩

theorem weightedSchemeValue_left_block {s : PathScheme BinaryIndex ρ κ} (s' : PathScheme BinaryIndex ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (blockDiagScheme s s' s.v 0) I j = weightedSchemeValue φ s I j := by
  refine weightedSchemeValue_zero_padding φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [blockDiagScheme]

theorem weightedSchemeValue_right_block (s : PathScheme BinaryIndex ρ κ) {s' : PathScheme BinaryIndex ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (blockDiagScheme s s' 0 s'.v) I j = weightedSchemeValue φ s' I j := by
  refine weightedSchemeValue_zero_padding φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [blockDiagScheme]

private theorem schemeTensor_sum_eq_add_blocks (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') :
    schemeTensor (s.directSum s') I E j = schemeTensor (blockDiagScheme s s' s.v 0) I E j + schemeTensor (blockDiagScheme s s' 0 s'.v) I E j := by
  funext z
  simp only [schemeTensor, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = schemeAssignment (s.directSum s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [blockDiagScheme, PathScheme.directSum, PathScheme.glueWith]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem sum_matrix_ne_zero {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.directSum s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_weightedSchemeValue_sum_le {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (weightedSchemeValue φ (s.directSum s') I j / φ.G) ≤
      Real.exp (weightedSchemeValue φ s I j / φ.G) + Real.exp (weightedSchemeValue φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then schemeTensor (blockDiagScheme s s' s.v 0) I E j else schemeTensor (blockDiagScheme s s' 0 s'.v) I E j
  have hT : ∑ b, T b = schemeTensor (s.directSum s') I E j := by simp [T, schemeTensor_sum_eq_add_blocks]
  have h := φ.exp_weighted_sum_le T (schemeWeights (s.directSum s') I E j) le_rfl hG (hT ▸ schemeTensor_ne_zero (sum_matrix_ne_zero (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← weightedSchemeValue_left_block φ s' hs hj, ← weightedSchemeValue_right_block φ s hs' hj]
  rfl

theorem replicated_scheme_value {M : Type} [Fintype M] {S : Finset (SchemeVertex E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : PathScheme BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (replicateLabels ho m₀ (schemeLabeledTensor s I E j)).val φ (.inl false) (fun a => schemeWeights s I E j (.inl false) a.1) =
      weightedSchemeValue φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (val_replicateLabels φ ho m₀ (exists_nonzero_scheme_coefficient hs hj) _).trans (congrArg (· + _) (scheme_labeled_val_eq φ s))

theorem weightedSchemeValue_self_sum {s : PathScheme BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (s.directSum s) I j = weightedSchemeValue φ s I j + φ.g univ * Real.log 2 := by
  have h := replicated_scheme_value φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, weightedSchemeValue, ← scheme_labeled_val_eq]
  refine (LabeledTensor2.val_eq_of_zero_off_range (N := schemeLabeledTensor (s.directSum s) I E j) (N' := replicateLabels (mem_univ _) false (schemeLabeledTensor s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((exists_nonzero_scheme_coefficient hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [replicateLabels, schemeLabeledTensor, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def gluingDegree : SchemeVertex E → SchemeAlphabet (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem weightedSchemeValue_sum_le_glue (s : PathScheme BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme BinaryIndex ρ' κ') (hs : (s.directSum s').v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (s.directSum s') I j ≤ weightedSchemeValue φ (s.glueWith u s') I j := by
  refine weightedValue_min_degree_le φ gluingDegree 1 (fun x hx => ?_) (fun x => ?_) (schemeTensor_ne_zero hs hj) _
  · obtain ⟨r, i, ω, rfl, hWitness⟩ := SchemeSliceEstimates.exists_assignment_of_ne_zero hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, gluingDegree, schemeAssignment, PathScheme.glueWith] at hWitness ⊢
  by_cases hx : ∃ r i ω, x = schemeAssignment (s.directSum s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [SchemeSliceEstimates.scheme_tensor_assignment, show schemeTensor (s.glueWith u s') I E j (schemeAssignment (s.directSum s') I E j r i ω) = _ from
      SchemeSliceEstimates.scheme_tensor_assignment r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, gluingDegree, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  · have h0 (w : Matrix ρ κ' ℤ) : schemeTensor (s.glueWith w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := SchemeSliceEstimates.exists_assignment_of_ne_zero h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
