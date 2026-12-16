/- Reading edition
Combines computations about rational matrix Lie algebras to establish the Mumford–Tate
algebra statement. These cover base change of submodules, compatibility of rational linear
functionals with products and brackets, symmetric matrices, and dimensions of block
subalgebras.
-/

import P.MixedShimura.H.HypothesisBundlesAndAssembly
import P.MixedShimura.R.RationalSpansAndFunctionals

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SpecialLieStructure
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mem_baseChangeSubmodule_iff {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ baseChangeSubmodule ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := LocalUniformization.mem_scalar_extension_iff_map_mem
theorem mem_degreeBlock_iff {G : ℕ} {𝔩 : Lie G} {Y : MatrixFamily G ℂ} : Y ∈ MixedShimura2.degreeBlock 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_baseChangeSubmodule_iff (U := 𝔩.toSubmodule)
theorem map_toC_mul {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : MatrixFamily G ℚ) (Y : MatrixFamily G ℂ) : (MixedShimura2.toC A * Y).map l = A * Y.map l :=
  LocalUniformization.map_functional_rat_mul l A Y
theorem map_mul_toC {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : MatrixFamily G ℚ) (Y : MatrixFamily G ℂ) : (Y * MixedShimura2.toC A).map l = Y.map l * A :=
  LocalUniformization.map_functional_mul_rat2 l Y A
theorem map_commutator_toC {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : MatrixFamily G ℚ) (Y : MatrixFamily G ℂ) :
    (Y * MixedShimura2.toC A - MixedShimura2.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← map_toC_mul, ← map_mul_toC]
  ext; simp
theorem J_map3 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem map_preserves2 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : MatrixFamily G R} (h : IsInfinitesimallySymplectic A) :
    IsInfinitesimallySymplectic (A.map f) := by
  have := congrArg (fun B : MatrixFamily G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, J_map3, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem isInfSymplectic_map_linear {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : MatrixFamily G ℂ} (h : IsInfinitesimallySymplectic Y) : IsInfinitesimallySymplectic (Y.map l) := by
  have e : J (Fin G) ℂ = MixedShimura2.toC (J (Fin G) ℚ) := (J_map3 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : MatrixFamily G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, map_toC_mul, map_mul_toC, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def parabolicLieSubalgebra (g r : ℕ) : Lie (g + r) where
  carrier := {A | IsParabolicInfinitesimal A}
  zero_mem' := ⟨by simp [IsInfinitesimallySymplectic], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold IsInfinitesimallySymplectic at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem blockMatrix_zero_zero {R : Type} [Field R] (S : ReducedFourVertexData r R) : toSubmodule2 (0 : R) 0 (0 : IsPowerProductForm g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  simp only [toSubmodule2, matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [e3]
theorem toSubmodule_map_zero {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : ReducedFourVertexData r R) :
    (toSubmodule2 (0 : R) 0 (0 : IsPowerProductForm g r R) S).map f = toSubmodule2 (0 : R') 0 (0 : IsPowerProductForm g r R') (S.map f) := by
  rw [blockMatrix_zero_zero, blockMatrix_zero_zero]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem periodGraph_conj_upper_block {G : ℕ} (T S : CoordinateFamily G) : periodGraphQuotient T * (fromBlocks 0 S 0 0 : MatrixFamily G ℂ) * periodGraphInclusion T = S := by
  simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem conj_isSymm {G : ℕ} {T : CoordinateFamily G} (hT : T.IsSymm) {A : MatrixFamily G ℂ} (h : IsInfinitesimallySymplectic A) : (periodGraphQuotient T * A * periodGraphInclusion T).IsSymm := by
  have e : periodGraphQuotient T = (periodGraphInclusion T)ᵀ * J (Fin G) ℂ := by
    simp [periodGraphQuotient, periodGraphInclusion, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def symmetricMatrices (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def lowerCornerEmbedding (g r : ℕ) : CoordinateFamily r →ₗ[ℂ] CoordinateFamily (g + r) where
  toFun := idempotent_combination_mul g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_combination_mul]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_combination_mul]

theorem finrank_parabolic_eq_triangular {T : CoordinateFamily (g + r)} (hT : T.IsSymm) : hFinMod (parabolicLieSubalgebra g r) T = (g + r) * (g + r + 1) / 2 := by
  refine LocalUniformization.finrank_symmetric_matrices2 _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact conj_isSymm hT (map_preserves2 (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ baseChangeSubmodule ℂ (symmetricMatrices (g + r)) := mem_baseChangeSubmodule_iff.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [IsInfinitesimallySymplectic, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [MixedShimura2.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), periodGraph_conj_upper_block]

theorem rank_eq_finrank (m1 : LieBlockAlgebraStatement) (𝔲 : Sub r) (T : CoordinateFamily (g + r)) : hFinMod (modular_uniform_below_budget g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : ReducedFourVertexData r ℚ, (periodGraphQuotient T * (MixedShimura2.toC (toSubmodule2 0 0 (0 : IsPowerProductForm g r ℚ) S) : MatrixFamily (g + r) ℂ) : Matrix (Fin (g + r)) (SymplecticIndex (g + r)) ℂ) * periodGraphInclusion T =
      lowerCornerEmbedding g r (S.map Rat.cast) := fun S => by
    rw [MixedShimura2.toC, toSubmodule_map_zero _ Rat.cast_zero, blockMatrix_zero_zero, periodGraph_conj_upper_block]; rfl
  have e : (fun A : MatrixFamily (g + r) ℚ => (periodGraphQuotient T * MixedShimura2.toC A : Matrix (Fin (g + r)) (SymplecticIndex (g + r)) ℂ) * periodGraphInclusion T) '' (modular_uniform_below_budget g 𝔲 : Set (MatrixFamily (g + r) ℚ)) =
      lowerCornerEmbedding g r '' ((fun A : ReducedFourVertexData r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (ReducedFourVertexData r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (lowerCornerEmbedding g r) := fun S S' h => by
    ext i j
    simpa [lowerCornerEmbedding, idempotent_combination_mul] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [hFinMod, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact LocalUniformization.finrank_scalar_extension 𝔲
theorem mem_unipotentBlock_iff (m1 : LieBlockAlgebraStatement) (𝔲 : Sub r) (Y : MatrixFamily (g + r) ℂ) :
    Y ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g 𝔲) ↔ ∃ S ∈ baseChangeSubmodule ℂ 𝔲, Y = toSubmodule2 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : ReducedFourVertexData r ℂ), toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S + t • toSubmodule2 0 0 0 S' = toSubmodule2 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : toSubmodule2 (0 : ℂ) 0 (0 : IsPowerProductForm g r ℂ) 0 = 0 := by rw [blockMatrix_zero_zero]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, toSubmodule_map_zero _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact mem_degreeBlock_iff.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, mem_baseChangeSubmodule_iff.1 hS l, toSubmodule_map_zero _ (map_zero l) S⟩

theorem mem_sInf_lie_iff {G : ℕ} {𝒮 : Set (Lie G)} {A : MatrixFamily G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem mumfordTate_statement_holds (l1 : coefficientNorm2) (m1 : LieBlockAlgebraStatement) (hHeightSpec6 : MixedCoordinateStatement) (hMonotone5 : ComplexStructureEquivariance) : MumfordTateAlgebraStatement := by
  intro g r
  have hTProp : ∀ T ∈ siegelBlockMatrices g r, IsInfinitesimallySymplectic (local_rules (hcLe2 (tau2 T))) := fun T hT => map_preserves2 ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ siegelBlockMatrices g r, inducedMap T ∈ MixedShimura2.degreeBlock (parabolicLieSubalgebra g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (inducedMap T) I).2 ⟨_, _, _, hTProp T hT,
      ((((hHeightSpec6 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (hMonotone5 g r T hT).2.2.1⟩
    refine mem_degreeBlock_iff.2 fun l => ⟨isInfSymplectic_map_linear l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ mixedLieDomain 𝔥 ↔ T ∈ siegelBlockMatrices g r ∧ inducedMap T ∈ MixedShimura2.degreeBlock 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((hMonotone5 g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((hMonotone5 g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ MixedShimura2.degreeBlock 𝔩 → Y ∈ MixedShimura2.degreeBlock 𝔨 := fun h _ y =>
    mem_degreeBlock_iff.2 fun l => h (mem_degreeBlock_iff.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨parabolicLieSubalgebra g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, finrank_parabolic_eq_triangular hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, mem_degreeBlock_iff, mem_sInf_lie_iff]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, inducedMap T ∈ MixedShimura2.degreeBlock 𝔥 → MixedShimura2.partner T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have hMemT : inducedMap T ∈ MixedShimura2.degreeBlock (MixedShimura2.partner T) := mem_degreeBlock_iff.2 fun l => mem_sInf_lie_iff.2 fun 𝔥 h => mem_degreeBlock_iff.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, hMemT⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => mem_degreeBlock_iff.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (mem_degreeBlock_iff.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => mem_degreeBlock_iff.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ parabolicLieSubalgebra g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [map_commutator_toC]; exact 𝔥.lie_mem (mem_degreeBlock_iff.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => map_commutator_toC l A _ ▸ mem_degreeBlock_iff.1 (n.2.2 A hA) l
  · rw [map_commutator_toC]; exact (𝔩.mem_normalizer_iff _).1 (n (mem_degreeBlock_iff.1 hMemT l)) A hA
  · exact mem_degreeBlock_iff.2 fun l => ⟨mem_degreeBlock_iff.1 ((md' _ _).1 h).2 l, mem_degreeBlock_iff.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => mem_degreeBlock_iff.2 fun l => ⟨mem_degreeBlock_iff.1 a l, mem_degreeBlock_iff.1 (gp T' h') l⟩⟩
  have up : modular_uniform_below_budget g 𝔲 ≤ parabolicLieSubalgebra g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [IsInfinitesimallySymplectic], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : MatrixFamily g ℂ) (v v' : IsPowerProductForm g r ℂ) (S S' : ReducedFourVertexData r ℂ),
      toSubmodule2 I a v S - toSubmodule2 I a' v' S' = toSubmodule2 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, hMonoT⟩ := (hHeightSpec6 g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left hMemT⟩, ⟨hT, up, fun A hA => ?_⟩,
    rank_eq_finrank m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [MixedShimura2.toC, toSubmodule_map_zero _ Rat.cast_zero, (hMonotone5 g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (hTProp T hT) (by simp [IsInfinitesimallySymplectic])]
    exact (mem_unipotentBlock_iff m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [scaledBoxBudget]⟩
  · obtain ⟨S, hS, e⟩ := (mem_unipotentBlock_iff m1 𝔲 _).1 h
    rw [(hMonotone5 g r T hT).2.2.1, (hMonotone5 g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, e3⟩ := e
    have t1 : tau2 T' = tau2 T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : lowerUnit T' = lowerUnit T := by
      ext i j
      simpa [local_rules] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at e3
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [hMonoT, ← e3, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((hHeightSpec6 g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (mem_baseChangeSubmodule_iff.1 hS l)).apply i j)
    obtain ⟨hBoundedPreds, hScalars, hDeltaLe, hTensor, -⟩ := (hHeightSpec6 g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ (p2.add hs)
    rw [← hMonoT] at hBoundedPreds hScalars hDeltaLe hTensor
    refine ⟨hBoundedPreds, (mem_unipotentBlock_iff m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(hMonotone5 g r T hT).2.2.1, (hMonotone5 g r _ hBoundedPreds).2.2.1, sub, hScalars, hDeltaLe, hTensor, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem mumfordTate_of_inputs : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement :=
  fun G m1 _ hHeightSpec6 hMonotone5 => mumfordTate_statement_holds G.f.hCoefficientNorm m1 hHeightSpec6 hMonotone5

end MixedShimura2.SpecialLieStructure
