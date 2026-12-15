/- Reading edition
Establishes determinant factorizations, polynomial matrix identities and symplectic
transformation formulas for period graphs, including explicit evaluations of the mixed
blocks.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.PeriodFrames
open Matrix Complex PureShimura2 MixedDatum
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance e3 local_rules)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem det_lower_block_triangular (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem det_comparison_of_same_kernel (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem exists_linear_factor_of_ker_le2 (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem exists_right_inverse_of_full_row_rank {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def liftToGenericFiber (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem pointwise_mulVec_apply (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : liftToGenericFiber q M x t = M *ᵥ x t := rfl
theorem det_pointwise_mulVec (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (liftToGenericFiber q M) = M.det ^ q := by
  rw [liftToGenericFiber, LinearMap.det_pi]; simp
theorem lift_mul_eq_comp [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : liftToGenericFiber q (M * N) = liftToGenericFiber q M ∘ₗ liftToGenericFiber q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def BoundedEntries (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem BoundedEntries.partitionEntropy (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : BoundedEntries F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem BoundedEntries.entry_polynomial (h : BoundedEntries F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem BoundedEntries.k (A : Matrix a b ℂ) : BoundedEntries fun _ : κ → ℂ => A := .partitionEntropy fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem BoundedEntries.add (h : BoundedEntries F) (h' : BoundedEntries F') : BoundedEntries fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem BoundedEntries.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : BoundedEntries F) (h' : BoundedEntries F') : BoundedEntries fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem BoundedEntries.congr (h : BoundedEntries F) (e : ∀ x, F x = F' x) : BoundedEntries F' := funext e ▸ h
theorem BoundedEntries.translateWitt (h : BoundedEntries F) : BoundedEntries fun x => (F x)ᵀ := .partitionEntropy fun i j => h.entry_polynomial j i
theorem BoundedEntries.ratio_scalar_descends [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : BoundedEntries Φ := .partitionEntropy fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem right_base_of_compatible_forms {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := BoundedEntries.ratio_scalar_descends ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : CoordinateFamily G} {X Z : MatrixFamily G ℂ}
theorem graph_quotient_eq_transpose_mul_J (h : T.IsSymm) : periodGraphQuotient T = (periodGraphInclusion T)ᵀ * J (Fin G) ℂ := by
  rw [periodGraphQuotient, periodGraphInclusion, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem graph_quotient_mul_symplectic_lie (h : T.IsSymm) (s : IsInfinitesimallySymplectic X) : periodGraphQuotient T * X = -((X * periodGraphInclusion T)ᵀ * J (Fin G) ℂ) := by
  rw [graph_quotient_eq_transpose_mul_J h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem eq_zero_of_neg_eigenvector_and_ker (h : X * periodGraphInclusion T = I • periodGraphInclusion T) {z : SymplecticIndex G → ℂ} (a : X *ᵥ z = -I • z) (b : periodGraphQuotient T *ᵥ z = 0) : z = 0 := by
  have e : z = periodGraphInclusion T *ᵥ (z ∘ Sum.inr) := by
    rw [periodGraphQuotient, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [periodGraphInclusion, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem mul_graph_inclusion_eq {γ : MatrixFamily G ℤ} (h : (Siegel2.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * periodGraphInclusion T = periodGraphInclusion (Siegel2.act2 γ T) * Siegel2.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), periodGraphInclusion, fromBlocks_mul_fromRows]
  rw [periodGraphInclusion, fromRows_mul, Siegel2.act2, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [Siegel2.den]
theorem cast_mem_symplectic_group (γ : Siegel2.SubFamily G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem det_transformed_block_mul_det_den (γ : Siegel2.SubFamily G) (h : (Siegel2.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (Siegel2.act2 γ.1 T).IsSymm) :
    (periodGraphQuotient (Siegel2.act2 γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : CoordinateFamily G) (0 : CoordinateFamily G)).det * (Siegel2.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (Siegel2.den _ _), ← det_mul, graph_quotient_eq_transpose_mul_J s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← mul_graph_inclusion_eq h, transpose_mul, Matrix.mul_assoc (periodGraphInclusion T)ᵀ, Matrix.mul_assoc (periodGraphInclusion T)ᵀ,
    SymplecticGroup.mem_iff'.1 (cast_mem_symplectic_group γ), ← graph_quotient_eq_transpose_mul_J s, periodGraphQuotient, fromCols_mul_fromRows]
  simp
theorem isInfinitesimallySymplectic_map {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : MatrixFamily G R} (h : IsInfinitesimallySymplectic A) :
    IsInfinitesimallySymplectic (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [IsInfinitesimallySymplectic, ← Matrix.map_J _ f]; exact this
theorem exists_representation_and_projection : IsInfinitesimallySymplectic (0 : MatrixFamily G ℂ) := by simp [IsInfinitesimallySymplectic]
variable (c : ℂ) (a : MatrixFamily g ℂ) (v : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ) (T : CoordinateFamily (g + r))
theorem block_apply_inl_inr_inr (i : SymplecticIndex g) (j : Fin r) : toSubmodule2 c a v S (e3 g r (.inl i)) (e3 g r (.inr (.inr j))) = v i j := by simp [toSubmodule2, MixedShimura2.matrixBlock]
theorem lie_block_zero : toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) 0 = 0 := by simp [toSubmodule2, MixedShimura2.matrixBlock]
theorem smul_block_matrix (M : LieBlockAlgebraStatement) (t : ℂ) : t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
  simpa only [lie_block_zero, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem lie_block_add (M : LieBlockAlgebraStatement) (c' : ℂ) (a' : MatrixFamily g ℂ) (v' : IsPowerProductForm g r ℂ) (S' : ReducedFourVertexData r ℂ) :
    toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem castAdd_ne_natAdd (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem graph_eval_vector_block (i : Fin g) (j : Fin r) :
    (periodGraphQuotient T * toSubmodule2 0 0 v S * periodGraphInclusion T) (Fin.castAdd r i) (Fin.natAdd g j) = (periodGraphQuotient (MixedShimura2.tau2 T) * v) i j := by
  simp [mul_apply, ← (e3 g r).sum_comp, toSubmodule2, MixedShimura2.matrixBlock]
  simp [e3, periodGraphQuotient, periodGraphInclusion, one_apply, MixedShimura2.tau2, castAdd_ne_natAdd]
theorem graph_eval_symmetric_block (i j : Fin r) : (periodGraphQuotient T * toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S * periodGraphInclusion T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (e3 g r).sum_comp, toSubmodule2, MixedShimura2.matrixBlock]
  simp [e3, periodGraphQuotient, periodGraphInclusion, one_apply]
end
end MixedShimura3.PeriodFrames
