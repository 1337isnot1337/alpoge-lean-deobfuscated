/- Reading edition
Builds labeled tensors from schemes over binary indices and identifies their values with
weighted values of scheme tensors. Records convergence of explicit error terms to zero
along the ingredients filter.
-/

module

public import P.Auxiliary.P.PathRelationsAdditivityPart2
public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem scheme_labels_injective (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties2 I j => schemeAssignment s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [schemeAssignment] at h1 h2
  rw [h1.1, h2.1, CMFieldProperties2.class_word_bot_injective h1.2]

def schemeLabeledTensor (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : LabeledTensor2 (SchemeVertex E) where
  U := ρ × κ × CMFieldProperties2 I j
  X := SchemeAlphabet ρ κ I j
  c u := s.v u.1 u.2.1
  l u := schemeAssignment s I E j u.1 u.2.1 u.2.2
  inj := scheme_labels_injective s I E j

theorem scheme_labeled_val_eq (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) :
    (schemeLabeledTensor s I E j).val φ (.inl false) (schemeWeights s I E j (.inl false)) =
      φ.weightedValue (schemeTensor s I E j) (schemeWeights s I E j) := by
  unfold LabeledTensor2.val
  congr 1
  · funext z
    simp only [LabeledTensor2.toTensor2, schemeLabeledTensor, schemeTensor]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [schemeWeights]

def schemeSumContext (φ : WeightedValuationBounds (SchemeVertex E)) (v : Matrix ρ κ ℤ) (s' : PathScheme BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0) : ValueContext ρ κ E :=
  ⟨φ, v, schemeLabeledTensor s' I E j, schemeWeights s' I E j (.inl false), h⟩

theorem scheme_sum_value_eq_relation_value (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0) :
    φ.weightedValue (schemeTensor (s.directSum s') I E j) (schemeWeights (s.directSum s') I E j) =
      (schemeSumContext φ s.v s' I j h).relationValue (pathRelations s.x I E j) fun i => s.β i - scaledPathLogCount (s.x i) I j := by
  obtain ⟨inst⟩ := CMFieldProperties2.nonempty_of_card_le2 hj
  rw [← scheme_labeled_val_eq, ValueContext.relationValue]
  refine (LabeledTensor2.val_eq_of_zero_off_range φ (.inl false) (N := schemeLabeledTensor (s.directSum s') I E j)
    (N' := (schemeSumContext φ s.v s' I j h).combinedTensor (pathRelations s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [schemeLabeledTensor, PathScheme.directSum, PathScheme.glueWith]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [schemeLabeledTensor, ValueContext.combinedTensor, schemeSumContext, PathScheme.directSum, PathScheme.glueWith]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [ValueContext.combinedTensor]
      rw [ValueContext.matrix_labels_eq_iff]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [schemeLabeledTensor, schemeAssignment, stepIndex, CMFieldProperties2.class_word_bot_injective.eq_iff]
      · simp only [schemeLabeledTensor, schemeAssignment, stepIndex, vertexSetoid, pathRelations, PathScheme.directSum, PathScheme.glueWith, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [schemeLabeledTensor, ValueContext.combinedTensor, ValueContext.indeterminateValues2, schemeSumContext, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, inst), by simpa [ValueContext.combinedTensor, schemeSumContext] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [ValueContext.combinedTensor, ValueContext.wt, ValueContext.indeterminateValues2, stepIndex, schemeLabeledTensor, schemeAssignment, schemeWeights, schemeSumContext, PathScheme.directSum,
        PathScheme.glueWith]

theorem comparison_error_tendsto_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (dyadicScale p.2 * (p.2 + 1)) + K' / p.1)
      slope_one_ingredients (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => dyadicScale j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, dyadicScale, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (dyadicScale j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem eventually_pos_and_level_ge (j₀ : ℕ) : ∀ᶠ p in slope_one_ingredients, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold slope_one_ingredients
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
