/- Reading edition
Shows that scheme values do not increase under integer matrix transforms p·v·q up to a
log-cardinality term, are invariant under path renamings, and are unchanged by rescaling
one column with compensating weight.
-/

module

public import P.Auxiliary.S.SchemeValueBlockInequalitiesPart2
public import P.Auxiliary.S.SchemeTensorEntropyBoundsPart2
import P.Auxiliary.S.SchemeTensorSliceSupportPart3
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ} (φ : WeightedValuationBounds (SchemeVertex E))

open Classical in
private def matrixTransformCoeff (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    SchemeVertex E → SchemeAlphabet ρ' κ' I j → SchemeAlphabet ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem prod_matrix_transform_coeff {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : CMFieldProperties2 I j) (m : κ') (x : SchemeVertex E → SchemeAlphabet ρ' κ' I j) :
    ∏ v, matrixTransformCoeff p q v (x v) (schemeAssignment s I E j r i ω v, if v ∈ base_proof E then m else m₀) =
      ∑ r', if x = schemeAssignment s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : SchemeVertex E))]
    · simp [hqm]
    · simp [matrixTransformCoeff, schemeAssignment, base_proof, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = schemeAssignment s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [matrixTransformCoeff, schemeAssignment, base_proof, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (MatrixConstruction2.scheme_labels_injective h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra hNonzero
  have hWitness := fun v => prod_ne_zero_iff.1 hNonzero v (mem_univ v)
  have ho := hWitness (.inl false)
  have ht := hWitness (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [matrixTransformCoeff, schemeAssignment, base_proof, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [schemeAssignment] using ho.1
  · simp [schemeAssignment, h, ht.1]
  · simpa [matrixTransformCoeff, schemeAssignment, base_proof, hx] using hWitness (.inr e)

theorem scheme_value_le_of_matrix_transform {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hWitness : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ s' I j ≤ weightedSchemeValue φ s I j + φ.g (base_proof E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((scheme_labeled_val_eq φ s').symm.trans_le (val_le_of_integer_transform (N := replicateLabels false_mem_nontrue_vertices m₀
    (schemeLabeledTensor s I E j)) (N' := schemeLabeledTensor s' I E j) (w := fun a => schemeWeights s I E j (.inl false) a.1) φ
    (.inl false) (matrixTransformCoeff p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (exists_nonzero_scheme_coefficient hs' hj) ?_)).trans_eq
    ((val_replicateLabels φ false_mem_nontrue_vertices m₀ (exists_nonzero_scheme_coefficient hs hj) _).trans
      (congrArg (· + φ.g (base_proof E) * Real.log (Fintype.card κ')) (scheme_labeled_val_eq φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (prod_matrix_transform_coeff p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × CMFieldProperties2 I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × CMFieldProperties2 I j) × κ', _
    simp [replicateLabels, schemeLabeledTensor, hWitness, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [schemeLabeledTensor, replicateLabels, schemeWeights, schemeAssignment, hx] using hb

private theorem card_image_eq_of_equiv_fibers {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem scaled_path_log_count_move {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (x : PartitionPath BinaryIndex) :
    scaledPathLogCount (x.move g) I j = scaledPathLogCount x I j := by
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  have key (Y : ConfigPartition BinaryIndex) : logClassWordCount (Y.move g) I j = logClassWordCount Y I j := by
    unfold logClassWordCount
    rw [card_image_eq_of_equiv_fibers e (he Y)]
  simp only [scaledPathLogCount, PartitionPath.move, key]

theorem scheme_value_sum_rename_left (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') {g : Equiv.Perm (Config BinaryIndex)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ ((s.mapPaths (PartitionPath.move g)).directSum s') I j = weightedSchemeValue φ (s.directSum s') I j := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => exists_nonzero_scheme_coefficient h hj
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  unfold weightedSchemeValue
  rw [scheme_sum_value_eq_relation_value φ (s.mapPaths (PartitionPath.move g)) s' hj h, scheme_sum_value_eq_relation_value φ s s' hj h]
  simp only [PathScheme.mapPaths, scaled_path_log_count_move hg]
  refine (ValueContext.relation_value_eq_of_equiv _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section scaleColumn
variable [DecidableEq κ] (s : PathScheme BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem scheme_tensor_scale_column (z : SchemeVertex E → SchemeAlphabet ρ κ I j) :
    schemeTensor (s.scaleColumn i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * schemeTensor s I E j z := by
  simp only [schemeTensor, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show schemeAssignment (s.scaleColumn i a c) I E j r i' ω = schemeAssignment s I E j r i' ω from rfl]
  by_cases hz : z = schemeAssignment s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [PathScheme.scaleColumn, schemeAssignment, hi]
  · simp [hz]

private theorem scheme_slice_scale_column (n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    typeModel (s.scaleColumn i a c) I E j n τ = (a : ℚ) ^ colCount τ i • typeModel s I E j n τ := by
  funext z
  simp only [typeModel, coordinateSubmodule, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [scale2, scheme_tensor_scale_column, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem frequency_weight_scale_column (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights (s.scaleColumn i a c) I E j) τ =
      frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ + c * colCount τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - scaledPathLogCount (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - scaledPathLogCount (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [frequencyWeight, typeWeights, Fintype.sum_sum_type, PathScheme.scaleColumn, key, sum_add_distrib, colCount]

theorem scheme_value_scale_column (ha : a ≠ 0)
    (h : ∀ {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleColumn i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    weightedSchemeValue φ (s.scaleColumn i a 1) I j = weightedSchemeValue φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNonzero (n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
      typeModel (s.scaleColumn i a 1) I E j n τ ≠ 0 ↔ typeModel s I E j n τ ≠ 0 := by
    rw [scheme_slice_scale_column]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (hp : typeModel s I E j n τ ≠ 0) :
      φ.val (typeModel (s.scaleColumn i a 1) I E j n τ) +
        frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights (s.scaleColumn i a 1) I E j) τ =
      φ.val (typeModel s I E j n τ) + frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ := by
    rw [scheme_slice_scale_column, val_pow_smul_eq_sub φ ha' h hp, frequency_weight_scale_column]
    ring
  rw [weightedSchemeValue, weightedSchemeValue, typeWeights_eq_fst, typeWeights_eq_fst]
  exact le_antisymm
    (weighted_val_le_of_slice_bounds φ _ _ _ _ (schemeTensor_ne_zero hs' hj) fun n τ hp =>
      ⟨(hNonzero n τ).1 hp, (key n τ ((hNonzero n τ).1 hp)).le⟩)
    (weighted_val_le_of_slice_bounds φ _ _ _ _ (schemeTensor_ne_zero hs hj) fun n τ hp =>
      ⟨(hNonzero n τ).2 hp, (key n τ hp).ge⟩)

end scaleColumn
end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
