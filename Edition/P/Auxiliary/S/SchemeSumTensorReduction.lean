/- Reading edition
For j ≥ |I|, rewrites a direct-sum valuation as a relation value if the first matrix or
second labeled tensor is nonzero. The comparison error tends to zero along scaleLevelFilter.
-/

module

public import P.Auxiliary.D.DisjointPathAdditionEstimate
public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem schemeAssignment_injective (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × BalancedWord I j => schemeAssignment s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from BalancedWord.class_word_bot_injective h2, show r = r' from Sum.inr.inj h3]

def schemeLabeledTensor (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : LabeledTensor2 (SchemeVertex E) where
  U := ρ × κ × BalancedWord I j
  X := SchemeAlphabet ρ κ I j
  c u := s.v u.1 u.2.1
  l u := schemeAssignment s I E j u.1 u.2.1 u.2.2
  inj := schemeAssignment_injective s I E j

theorem scheme_labeled_val_eq (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) :
    (schemeLabeledTensor s I E j).val φ (.inl false) (schemeWeights s I E j (.inl false)) = φ.weightedValue (schemeTensor s I E j) (schemeWeights s I E j) := by
  have h1 : (schemeLabeledTensor s I E j).toTensor2 = schemeTensor s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ite_eq_of_iff Iff.rfl
  refine congrArg₂ φ.weightedValue h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [schemeWeights]

def schemeSumContext (φ : WeightedValuationBounds (SchemeVertex E)) (v : Matrix ρ κ ℤ) (s' : PathScheme BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0) : ValueContext ρ κ E :=
  ⟨φ, v, schemeLabeledTensor s' I E j, schemeWeights s' I E j (.inl false), h⟩

theorem scheme_sum_value_eq_relation_value (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0) :
    φ.weightedValue (schemeTensor (s.directSum s') I E j) (schemeWeights (s.directSum s') I E j) =
      (schemeSumContext φ s.v s' I j h).relationValue (pathRelations s.x I E j) fun i => s.β i - scaledPathLogCount (s.x i) I j := by
  have := BalancedWord.nonempty_of_card_le2 hj
  rw [← scheme_labeled_val_eq]
  refine (LabeledTensor2.val_eq_of_zero_off_range (N := schemeLabeledTensor (s.directSum s') I E j) (N' := (schemeSumContext φ s.v s' I j h).combinedTensor (pathRelations s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (ValueContext.exists_nonzero_combined_coeff ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (ValueContext.matrix_labels_eq_iff ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [schemeLabeledTensor, schemeAssignment, vertexIndex]) BalancedWord.class_word_bot_injective.eq_iff
      · exact and_congr (by simp [schemeLabeledTensor, schemeAssignment, vertexIndex]) BalancedWord.class_word_bot_injective.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [schemeLabeledTensor, schemeAssignment, vertexIndex]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [schemeSumContext, schemeLabeledTensor, schemeAssignment, PathScheme.directSum, PathScheme.glueWith]
  · rintro (_ | _) <;> rfl

theorem comparison_error_tendsto_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (dyadicScale p.2 * (p.2 + 1)) + K' / p.1) scaleLevelFilter (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => dyadicScale j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [dyadicScale, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eventually_pos_and_level_ge (j₀ : ℕ) : ∀ᶠ p in scaleLevelFilter, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
