/- Reading edition
P.M80916 · How far apart can two embeddings of the same lattice be?

M is a free commutative group of finite rank with at most t additive maps A a. V is a Euclidean
space of dimension at most t with linear maps B a such that ‖B a v‖ ≤ t ‖v‖ and the adjoint of
B a is B (adj a). Let ι and ι' be two injective additive maps from M to V with
ι(A a m) = B a (ι m), and the same for ι'. For both, inner products of elements of M are
integers, and every additive φ : M → ℤ has some χ in M with ⟨ι m, ι χ⟩ = d φ(m) for all m, where
1 ≤ d ≤ t. Then M has an automorphism u that commutes with every A a and satisfies
  ‖ι' (u m)‖² ≤ latticeComparisonBound t · ‖ι m‖²   for every m.

1. For m ≠ 0 the number ‖ι m‖² is a positive integer, so ‖ι m‖ ≥ 1 (source lines 15–22).
2. By P.M82692 the elements of norm at most dC generate M up to multiples, with
   C = approximationBound t. A maximal independent set among them has at most t elements, and its
   real span contains ι(M) (lines 24–43).
3. Choose a basis of M. Its images are linearly independent: their Gram matrix is integral, and
   if its determinant were 0, some m ≠ 0 would have ‖ι m‖ = 0 (lines 71–86). So the Gram matrix P
   is positive definite, and P[z] = ‖ι m‖² for the coordinate vector z of m (lines 52–69). It is
   an admissible form in the sense of P.M29362 for the matrices of the maps A a and the same map
   adj (lines 98–113). The elements in step 2 are as many as the rank of M. Their coordinates
   form an integer matrix of nonzero determinant whose rows have P-value at most (dC)² (lines
   115–134).
4. The same holds for ι' with the same basis, hence with the same matrices for the A a. P.M12575
   compares the two Gram matrices. It gives an integer matrix with integer inverse that commutes
   with the matrices of the A a. Its constant is taken as t + (tC)², which is at least t and at
   least (dC)² (lines 154–163). Translated back through the basis, the matrix is u (lines
   164–176).

The bound is a computable function of t (lines 138–144). It does not mention the rank, the maps
or d. P.M49154 applies the theorem to a ring of integer matrices.
-/

import P.AdditionalResults.C.ComputableScaledIdempotentFactorization
import P.AdditionalResults.S.ShortGenerationFromScaledDuality
import P.AdditionalResults.C.ComputableCentralizerComparisonBound

namespace Independence4

open RealInnerProductSpace Module

structure IntegralEmbeddingWithScaledDual {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : M →+ V)
    (d : ℕ) : Prop where
  injective : Function.Injective ι
  integral : ∀ a b, ∃ z : ℤ, ⟪ι a, ι b⟫ = z
  dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m

theorem IntegralEmbeddingWithScaledDual.isSeparated2 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : M →+ V} {d : ℕ} (h : IntegralEmbeddingWithScaledDual ι d) : IsSeparated3 ι := fun a ha => by
  obtain ⟨z, hz⟩ := h.integral a a
  have h0 : 0 < ‖ι a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem IntegralEmbeddingWithScaledDual.exists_short_spanning_family {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : M →+ V} {d t : ℕ} (h : IntegralEmbeddingWithScaledDual ι d) (d₀ : d ≠ 0) (ht : finrank ℝ V ≤ t) :
    ∃ r ≤ t, ∃ x : Fin r → M, ShortSpanningFamily ι x (d * approximationBound t) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖ι b‖ ≤ (d * approximationBound t : ℕ)} => ι b
  have := hi.finite
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have basis : ShortSpanningFamily ι (fun k => (b (e k)).1) (d * approximationBound t) := by
    refine ⟨hi.comp e e.injective, fun m => ?_, fun k => (b _).2⟩
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_short_span_of_dual ht h.isSeparated2 d₀ h.dual m
    rw [show Set.range (fun k => ι (b (e k))) = _ from e.surjective.range_comp fun k => ι (b k)]
    have key : ι (n • m) ∈ Submodule.span ℝ (Set.range fun k => ι (b k)) :=
      (AddSubgroup.closure_le ((Submodule.span ℝ (Set.range fun k => ι (b k))).toAddSubgroup.comap ι)).2
        (fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)) hn
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n₀)] at key
  obtain ⟨c, hc, -⟩ := basis.exists_factorial_coordinates h.isSeparated2 le_rfl
  exact ⟨_, hi.fintype_card_le_finrank.trans ht, _, basis, _, Nat.factorial_ne_zero _, fun m => ⟨_, hc m⟩⟩

section SupportingLemmas2

open Matrix IntegralMatrixReduction

variable {M V κ σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ] [DecidableEq κ]
  (b : Basis κ ℤ M) {ι : M →+ V} {d t T : ℕ}

omit [DecidableEq κ] in
private theorem dot_gram_mulVec_eq_inner (v : κ → V) (x y : κ → ℝ) :
    x ⬝ᵥ gram ℝ v *ᵥ y = ⟪Fintype.linearCombination ℝ v x, Fintype.linearCombination ℝ v y⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    dotProduct, mulVec, gram_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
private theorem gram_value_eq_norm_sq (v : κ → V) (x : κ → ℝ) :
    quadForm2 (gram ℝ v) x = ‖Fintype.linearCombination ℝ v x‖ ^ 2 := by
  rw [quadForm2, dot_gram_mulVec_eq_inner, real_inner_self_eq_norm_sq]

omit [DecidableEq κ] in
private theorem linear_combination_basis_eq_embed (ι : M →+ V) (m : M) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((↑) ∘ b.equivFun m) = ι m := by
  conv_rhs => rw [← b.sum_equivFun m]
  simp only [Fintype.linearCombination_apply, Function.comp_apply, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]

private theorem IntegralEmbeddingWithScaledDual.linearIndependent_basis_image (h : IntegralEmbeddingWithScaledDual ι d) :
    LinearIndependent ℝ fun k => ι (b k) := by
  choose g hg using h.integral
  have cast : gram ℝ (fun k => ι (b k)) = (of fun i j => g (b i) (b j)).map (↑) := Matrix.ext fun i j => hg _ _
  refine det_gram_ne_zero_iff_linearIndependent.1 ?_
  rw [cast, ← Int.cast_det, Int.cast_ne_zero]
  intro e
  obtain ⟨z, z₀, hz⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨m, rfl⟩ := b.equivFun.surjective z
  have h1 := gram_value_eq_norm_sq (fun k => ι (b k)) ((↑) ∘ b.equivFun m)
  have h2 : (of fun i j => g (b i) (b j)).map (↑) *ᵥ ((↑) ∘ b.equivFun m : κ → ℝ) = 0 := by
    ext i
    exact ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans (by rw [hz]; simp)
  rw [linear_combination_basis_eq_embed, quadForm2, cast, h2, dotProduct_zero] at h1
  have := h.isSeparated2 m fun m₀ => z₀ (by simp [m₀])
  nlinarith

private theorem linear_combination_mulVec_eq_action {A : M →+ M} {B : V →ₗ[ℝ] V} (hA : ∀ m, ι (A m) = B (ι m)) (x : κ → ℝ) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((LinearMap.toMatrix b b A.toIntLinearMap).map (↑) *ᵥ x) =
      B (Fintype.linearCombination ℝ (fun k => ι (b k)) x) := by
  rw [mulVec_eq_sum, map_sum, Fintype.linearCombination_apply ℝ _ x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_smul_eq_smul, map_smul, map_smul, ← hA, ← linear_combination_basis_eq_embed b ι (A (b j))]
  congr 2
  ext i
  simp [LinearMap.toMatrix_apply]

private theorem IntegralEmbeddingWithScaledDual.admissibleForm_gram (h : IntegralEmbeddingWithScaledDual ι d) {A : σ → M →+ M} {B : σ → V →ₗ[ℝ] V}
    {adj : σ → σ} (hA : ∀ a m, ι (A a m) = B a (ι m)) (adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u, B (adj a) v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ T * ‖v‖) :
    AdmissibleForm (fun a => LinearMap.toMatrix b b (A a).toIntLinearMap) adj T (gram ℝ fun k => ι (b k)) where
  posDef := posDef_gram_iff_linearIndependent.2 (h.linearIndependent_basis_image b)
  separated z z₀ := by
    obtain ⟨m, rfl⟩ := b.equivFun.surjective z
    rw [gram_value_eq_norm_sq, linear_combination_basis_eq_embed]
    exact one_le_pow₀ (h.isSeparated2 m fun m₀ => z₀ (by simp [m₀]))
  adjoint a := by
    refine ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      dot_gram_mulVec_eq_inner, dot_gram_mulVec_eq_inner, linear_combination_mulVec_eq_action b (hA _), linear_combination_mulVec_eq_action b (hA _), adjoint]
  bounded a x := by
    rw [gram_value_eq_norm_sq, gram_value_eq_norm_sq, linear_combination_mulVec_eq_action b (hA _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _) 2

private theorem IntegralEmbeddingWithScaledDual.hasShortBasis_gram [FiniteDimensional ℝ V] (h : IntegralEmbeddingWithScaledDual ι d) (d₀ : d ≠ 0)
    (ht : finrank ℝ V ≤ t) (hT : (d * approximationBound t) ^ 2 ≤ T) : HasShortBasis T (gram ℝ fun k => ι (b k)) := by
  obtain ⟨r, -, x, basis, -⟩ := h.exists_short_spanning_family d₀ ht
  have span : Submodule.span ℝ (Set.range fun k => ι (b k)) = Submodule.span ℝ (Set.range fun k => ι (x k)) := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => basis.hSpan35 _))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    rw [← Fintype.range_linearCombination]
    exact ⟨_, linear_combination_basis_eq_embed b ι _⟩
  let e : κ ≃ Fin r := Fintype.equivOfCardEq <| by
    rw [← finrank_span_eq_card (h.linearIndependent_basis_image b), span, finrank_span_eq_card basis.independent]
  refine ⟨of fun i => b.equivFun (x (e i)), fun e₀ => ?_, fun i => ?_⟩
  · obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e₀
    have h1 : ∑ k, z (e.symm k) • x k = ∑ k, (0 : Fin r → ℤ) k • x k := b.equivFun.injective <| by
      rw [map_sum, ← e.sum_comp]
      simp only [map_smul, e.symm_apply_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero]
      exact (vecMul_eq_sum _ _).symm.trans hz
    exact z₀ (funext fun i => by simpa using congrFun (basis.coeff_eq_of_sum_zsmul_eq h1) (e i))
  · refine ((gram_value_eq_norm_sq _ _).trans (congrArg (‖·‖ ^ 2) (linear_combination_basis_eq_embed b ι _))).trans_le ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (basis.short _) 2).trans ?_
    exact_mod_cast hT

end SupportingLemmas2

def latticeComparisonBound (t : ℕ) : ℕ := IntegralMatrixReduction.centralizerComparisonBound (t + (t * approximationBound t) ^ 2)

theorem computable_lattice_comparison_bound : Computable latticeComparisonBound := by
  have hH := IntegralMatrixReduction.computable_centralizerComparisonBound
  have hc := computable_coordinate_bound
  unfold latticeComparisonBound
  fun_prop

theorem exists_equivariant_aut_norm_sq_le : ∀ (M V σ : Type) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype σ]
    (A : σ → M →+ M) (B : σ → V →ₗ[ℝ] V) (adj : σ → σ) (ι ι' : M →+ V) (d t : ℕ), finrank ℝ V ≤ t →
    Fintype.card σ ≤ t → d ≠ 0 → d ≤ t → IntegralEmbeddingWithScaledDual ι d → IntegralEmbeddingWithScaledDual ι' d →
    (∀ a m, ι (A a m) = B a (ι m)) → (∀ a m, ι' (A a m) = B a (ι' m)) → (∀ a u v, ⟪B a u, v⟫ = ⟪u, B (adj a) v⟫) →
    (∀ a v, ‖B a v‖ ≤ t * ‖v‖) →
    ∃ u : M ≃+ M, (∀ a m, u (A a m) = A a (u m)) ∧ ∀ m, ‖ι' (u m)‖ ^ 2 ≤ latticeComparisonBound t * ‖ι m‖ ^ 2 := by
  classical
  intro M V σ _ _ _ _ _ _ _ A B adj ι ι' d t ht hσ d₀ hd h h' hA hA' adjoint bound
  let b := Free.chooseBasis ℤ M
  have bound' : ∀ a v, ‖B a v‖ ≤ (t + (t * approximationBound t) ^ 2 : ℕ) * ‖v‖ := fun a v =>
    (bound a v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _)) (norm_nonneg _))
  have hT : (d * approximationBound t) ^ 2 ≤ t + (t * approximationBound t) ^ 2 := le_add_left (by gcongr)
  obtain ⟨u, hu, comm, le⟩ := IntegralMatrixReduction.exists_commuting_unit_with_value_bound
    (((h.linearIndependent_basis_image b).fintype_card_le_finrank.trans ht).trans (Nat.le_add_right _ _))
    (hσ.trans (Nat.le_add_right _ _)) (h.admissibleForm_gram b hA adjoint bound') (h'.admissibleForm_gram b hA' adjoint bound')
    (h.hasShortBasis_gram b d₀ ht hT) (h'.hasShortBasis_gram b d₀ ht hT)
  let f := Matrix.toLinAlgEquiv b u
  refine ⟨AddEquiv.ofBijective f.toAddMonoidHom ((End.isUnit_iff _).1 (hu.map (Matrix.toLinAlgEquiv b))),
    fun a m => ?_, fun m => ?_⟩
  · have := congrArg (Matrix.toLinAlgEquiv b · m) (comm a)
    have e : Matrix.toLinAlgEquiv b (LinearMap.toMatrix b b (A a).toIntLinearMap) = (A a).toIntLinearMap :=
      Matrix.toLin_toMatrix b b _
    simp only [map_mul, e] at this
    exact this
  · have e : Matrix.mulVec (u.map ((↑) : ℤ → ℝ)) ((↑) ∘ b.equivFun m) = (↑) ∘ b.equivFun (f m) := by
      ext i
      refine ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans ?_
      exact congrArg Int.cast (congrFun (Matrix.repr_toLin b b u m) i).symm
    have := le ((↑) ∘ b.equivFun m)
    rwa [e, gram_value_eq_norm_sq, gram_value_eq_norm_sq, linear_combination_basis_eq_embed, linear_combination_basis_eq_embed] at this

end Independence4
