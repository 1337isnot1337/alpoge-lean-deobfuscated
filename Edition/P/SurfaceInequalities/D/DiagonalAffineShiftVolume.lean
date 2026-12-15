/- Reading edition
Shows that scaled standard basis vectors form a unit basis for the weighted supremum norm,
spanning the coordinate space, and uses this to derive the affine shift volume input.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace weighted_degree_of_mean_and_degree

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem sum_scaled_single_apply (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem diagonal_basis_unit_norm (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    IsOrthonormal2 b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [sum_scaled_single_apply, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem span_scaled_single_eq_top (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem eq_of_log_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x = size2 y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [size2] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem cofinite_finset_forall (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → NormalizedPlace L t → Prop) (h : ∀ j ∈ s, AlmostEverywhereOnPlaces (p j)) :
    AlmostEverywhereOnPlaces fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end weighted_degree_of_mean_and_degree

theorem weighted_degree_of_mean_and_degree : AffineShiftFromBase := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have hlNeZero : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose finiteFields hIndexBound17 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (finiteFields j).1 := fun j => (finiteFields j).2
  let N : FiniteIntermediateField L t := ⟨⨆ j, (finiteFields j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have hBoundLeN : ∀ j, (finiteFields j).1 ≤ N.1 := fun j => le_iSup (fun j => (finiteFields j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have hSpanTop : Submodule.span Ω (Set.range e₀) = ⊤ :=
    weighted_degree_of_mean_and_degree.span_scaled_single_eq_top σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have hSumApply : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := weighted_degree_of_mean_and_degree.sum_scaled_single_apply σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have hlComparable : ∀ j (b b' : NormalizedPlace L t), NormalizedPlace.MutuallyComparable N b b' → l j b = l j b' := fun j b b' h =>
    weighted_degree_of_mean_and_degree.eq_of_log_eq (hlNeZero j b) (hlNeZero j b') (hIndexBound17 j b b' fun a ha => h a (hBoundLeN j ha))
  have hDiagTop : HasGaloisOrthonormalBasis (weightedSupNorm2 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, weighted_degree_of_mean_and_degree.span_scaled_single_eq_top σ (fun j => c j b) fun j => hc0 j b,
      weighted_degree_of_mean_and_degree.diagonal_basis_unit_norm σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hlNeZero j b) fun j => hcb j b⟩,
      N, _, e₀, hSpanTop, ?_, ?_⟩
    · intro γ b b' hGamma a
      have hs : NormalizedPlace.MutuallyComparable N b b' := fun x hx => by
        rw [hGamma x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (hlComparable j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have hbCompose : ∀ x, b'.1 x = b.1 (γ x) := hGamma
      simp only [hSumApply, hbCompose, hl']
    · obtain ⟨a, ha, hab⟩ := weighted_degree_of_mean_and_degree.cofinite_finset_forall hM.both Finset.univ (fun j b => size2 (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        weighted_degree_of_mean_and_degree.eq_of_log_eq (hlNeZero j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans neg_log_one.symm)
      exact weighted_degree_of_mean_and_degree.diagonal_basis_unit_norm σ b.1 (fun j => l j b) (fun _ => 1) (fun j => hlNeZero j b) fun j => by simp [h1]
  refine ⟨hDiagTop, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, hBasisProp, -⟩ := hD.basis (weightedSupNorm2 l) _ e₀ (by rw [hSpanTop]; exact hDiagTop) hli
  rw [hSpanTop] at hBasisProp
  have hvol : ∀ b : NormalizedPlace L t, size2 (determinantNorm Ω (weightedSupNorm2 l b) e₀) = -∑ j, size2 (l j b) := by
    intro b
    have hFlattenEq := weighted_degree_of_mean_and_degree.diagonal_basis_unit_norm σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hlNeZero j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).change2 _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) hFlattenEq
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : determinantNorm Ω (weightedSupNorm2 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, dim_prod2 _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (hlNeZero _ b)]
    simp only [map_inv₀, hcb, neg_log_inv, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => size2 (l j b))]
  have hDimSum : (fun b => size2 (determinantNorm Ω (weightedSupNorm2 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => size2 (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.linear2.sum2 hM.both Finset.univ (fun j b => size2 (l j b)) fun j _ => (hl j).2
  rw [hBasisProp, hDimSum, hM.linear2.smul _ _ hs, hsum]
  ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
