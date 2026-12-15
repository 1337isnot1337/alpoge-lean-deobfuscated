/- Reading edition
Develops base change of rational matrix subspaces to ℝ and ℂ, the infinitesimally
symplectic submodule, linearity and commutator formulas for block matrices, and complex
spans of rational Lie algebras.
-/

import P.MixedShimura.M.MatrixCoefficientAlgebraTranslation
import P.MixedShimura.M.MinimalLieDataForMixedFamilies
import P.Siegel.M.MatrixDerivativeFunctionals
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem map_mem4 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ baseChangeSubmodule K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem mem_of_rational_projections_mem [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem linear_map_rat_mul_left [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem linear_map_mul_rat_right [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem ratCast_mul [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem ratCast_sub (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem rat_cast_mem_scalar_extension {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ baseChangeSubmodule K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem rationalSpan_le {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : baseChangeSubmodule K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem cast_mem_of_mem_span {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem local_rules_mem_span {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ baseChangeSubmodule ℝ U) : local_rules Y ∈ baseChangeSubmodule ℂ U :=
  mem_of_rational_projections_mem _ _ fun l => rat_cast_mem_scalar_extension (map_mem4 h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem local_rules_mul2 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : local_rules (A * B) = local_rules A * local_rules B :=
  Matrix.map_mul (f := ofRealHom)
theorem complexify_sub {m n : Type} (A B : Matrix m n ℝ) : local_rules (A - B) = local_rules A - local_rules B := Matrix.map_sub _ ofReal_sub _ _
theorem complexify_ratCast {m n : Type} (A : Matrix m n ℚ) : local_rules (A.map Rat.cast) = A.map Rat.cast := by ext; simp [local_rules]
theorem exists_rat_retraction_real : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem map_mul_J_right {m : Type} (f : R →+ R') (x : Matrix m (SymplecticIndex g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem map_J_mul_left {m : Type} (f : R →+ R') (x : Matrix (SymplecticIndex g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem is_symplectic_lie_map (f : R →+ R') {a : MatrixFamily g R} (h : IsInfinitesimallySymplectic a) : IsInfinitesimallySymplectic (a.map f) := by
  have h1 := congrArg (fun x : MatrixFamily g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), map_mul_J_right, map_J_mul_left, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem map_lie_block2 (f : R →+ R') (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    (toSubmodule2 c a v S).map f = toSubmodule2 (f c) (a.map f) (v.map f) (S.map f) := by
  have h := map_mul_J_right f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  simp only [toSubmodule2, matrixBlock, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def infSymplecticSubmodule (g : ℕ) (R : Type) [Field R] : Submodule R (MatrixFamily g R) where
  carrier := {a | IsInfinitesimallySymplectic a}
  zero_mem' := by simp [IsInfinitesimallySymplectic]
  add_mem' := fun {x y} (hx : IsInfinitesimallySymplectic x) (hy : IsInfinitesimallySymplectic y) => by
    change IsInfinitesimallySymplectic _
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : IsInfinitesimallySymplectic x) => by
    change IsInfinitesimallySymplectic _
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem is_symplectic_lie_zero : IsInfinitesimallySymplectic (0 : MatrixFamily g R) := (infSymplecticSubmodule g R).zero_mem
theorem pairing_infSymplectic_adjoint {a : MatrixFamily g R} (h : IsInfinitesimallySymplectic a) (x y : IsPowerProductForm g r R) : scaledBoxBudget (a * x) y = -scaledBoxBudget x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [scaledBoxBudget, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem pairing_zero_right4 (x : IsPowerProductForm g r R) : scaledBoxBudget x 0 = 0 := (pairingBilin2 R x).map_zero
theorem pairing_zero_left4 (x : IsPowerProductForm g r R) : scaledBoxBudget 0 x = 0 := (pairingBilin2 R).map_zero₂ x
theorem lie_block_zero2 : toSubmodule2 (0 : R) (0 : MatrixFamily g R) (0 : IsPowerProductForm g r R) 0 = 0 := by simp [toSubmodule2, matrixBlock]
def lieBlockLinearMap (m1 : LieBlockAlgebraStatement) (R : Type) [Field R] : (R × MatrixFamily g R × IsPowerProductForm g r R × ReducedFourVertexData r R) →ₗ[R] MatrixFamily (g + r) R where
  toFun p := toSubmodule2 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [lie_block_zero2] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : LieBlockAlgebraStatement) (c c' : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R)
include m1
theorem lie_block_add_lie_block : toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') :=
  ((lieBlockLinearMap m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem lie_block_sub_lie_block : toSubmodule2 c a v S - toSubmodule2 c' a' v' S' = toSubmodule2 (c - c') (a - a') (v - v') (S - S') :=
  ((lieBlockLinearMap m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem smul_lie_block2 (t : R) : t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) :=
  ((lieBlockLinearMap m1 R).map_smul t (c, a, v, S)).symm
theorem principal_block_lie_block : castBlock (toSubmodule2 c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem pairing_is_symm : (scaledBoxBudget v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem toSubmodule_injective2 (h : toSubmodule2 c a v S = toSubmodule2 c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem blockMatrix_commutator (h : IsInfinitesimallySymplectic a) (h' : IsInfinitesimallySymplectic a') : toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S =
    toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem blockMatrix_commutator_scalar_zero (h : IsInfinitesimallySymplectic a) (h' : IsInfinitesimallySymplectic a') : toSubmodule2 0 a v S * toSubmodule2 0 a' v' S' - toSubmodule2 0 a' v' S' * toSubmodule2 0 a v S =
    toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v) (scaledBoxBudget v v') := by
  rw [blockMatrix_commutator m1 h h']; simp
end

theorem toC_blockMatrix (c : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    MixedShimura2.toC (toSubmodule2 c a v S) = toSubmodule2 (c : ℂ) (MixedShimura2.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  map_lie_block2 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem toC_isInfSymplectic {a : MatrixFamily g ℚ} (h : IsInfinitesimallySymplectic a) : IsInfinitesimallySymplectic (MixedShimura2.toC a) := is_symplectic_lie_map (Rat.castHom ℂ).toAddMonoidHom h
theorem degreeBlock_le {𝔩 : Lie g} (W : Submodule ℂ (MatrixFamily g ℂ)) (h : ∀ A ∈ 𝔩, MixedShimura2.toC A ∈ W) : MixedShimura2.degreeBlock 𝔩 ≤ W :=
  rationalSpan_le (U := 𝔩.toSubmodule) W h
theorem toC_mem_complexSpan3 {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : MixedShimura2.toC A ∈ MixedShimura2.degreeBlock 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem map_mem_of_mem_degreeBlock {𝔩 : Lie g} {Y : MatrixFamily g ℂ} (h : Y ∈ MixedShimura2.degreeBlock 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  map_mem4 (U := 𝔩.toSubmodule) h l
theorem complexify_mem_complexSpan {𝔩 : Lie g} {Y : MatrixFamily g ℝ} (h : Y ∈ project2 𝔩) : local_rules Y ∈ MixedShimura2.degreeBlock 𝔩 := local_rules_mem_span (U := 𝔩.toSubmodule) h
theorem toC_mul4 (A B : MatrixFamily g ℚ) : MixedShimura2.toC (A * B) = MixedShimura2.toC A * MixedShimura2.toC B := ratCast_mul A B
theorem to_complex_sub (A B : MatrixFamily g ℚ) : MixedShimura2.toC (A - B) = MixedShimura2.toC A - MixedShimura2.toC B := ratCast_sub A B
theorem infSymplectic_of_mem_complexSpan {𝔩 : Lie g} (h : Siegel2.IsSymplecticLieSubalgebra 𝔩) {a : MatrixFamily g ℂ} (ha : a ∈ MixedShimura2.degreeBlock 𝔩) : IsInfinitesimallySymplectic a :=
  degreeBlock_le (infSymplecticSubmodule g ℂ) (fun A hA => toC_isInfSymplectic (h A hA)) ha
theorem commutator_mem_complexification {𝔩 : Lie g} {a z : MatrixFamily g ℂ} (ha : a ∈ MixedShimura2.degreeBlock 𝔩) (hz : z ∈ MixedShimura2.degreeBlock 𝔩) : a * z - z * a ∈ MixedShimura2.degreeBlock 𝔩 := by
  refine degreeBlock_le ((MixedShimura2.degreeBlock 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine degreeBlock_le ((MixedShimura2.degreeBlock 𝔩).comap (LinearMap.mulLeft ℂ (MixedShimura2.toC A) - LinearMap.mulRight ℂ (MixedShimura2.toC A)))
    (fun B hB => ?_) hz
  change MixedShimura2.toC A * MixedShimura2.toC B - MixedShimura2.toC B * MixedShimura2.toC A ∈ MixedShimura2.degreeBlock 𝔩
  rw [← toC_mul4, ← toC_mul4, ← to_complex_sub]
  exact toC_mem_complexSpan3 (𝔩.lie_mem hA hB)
def matrixCentralizer3 {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem mem_matrix_centralizer_iff {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ matrixCentralizer3 z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem realPart_isInfSymplectic {τ : CoordinateFamily g} (h : τ.IsSymm) : IsInfinitesimallySymplectic (local_rules (hcLe2 τ)) := by
  refine is_symplectic_lie_map ofRealHom.toAddMonoidHom (a := hcLe2 τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [IsInfinitesimallySymplectic, hcLe2, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem periodQuotient_mul_inclusion {G : ℕ} (T : CoordinateFamily G) : periodGraphQuotient T * periodGraphInclusion T = 0 := by simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]
theorem ev_eq_zero_iff_sub_I_mul_mul_add_I {T : CoordinateFamily (g + r)} (h : (left_supplement_of_base T).det ≠ 0) (y : MatrixFamily (g + r) ℂ) :
    ev T y = 0 ↔ (inducedMap T - I • 1) * y * (inducedMap T + I • 1) = 0 := by
  have u : IsUnit (left_supplement_of_base T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : CoordinateFamily (g + r), left_supplement_of_base T * fromRows k (0 : CoordinateFamily (g + r)) = periodGraphInclusion T * k := fun k => by
    rw [left_supplement_of_base, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : CoordinateFamily (g + r)), (inducedMap T + t • (1 : MatrixFamily (g + r) ℂ)) * (left_supplement_of_base T * fromRows a b) =
      left_supplement_of_base T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, inducedMap, Matrix.mul_assoc,
      ← Matrix.mul_assoc (left_supplement_of_base T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ,
      M = left_supplement_of_base T * fromRows ((left_supplement_of_base T)⁻¹ * M).toRows₁ ((left_supplement_of_base T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have hIAddINeZero : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change periodGraphQuotient T * y * periodGraphInclusion T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * periodGraphInclusion T = periodGraphInclusion T * (y * periodGraphInclusion T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * periodGraphInclusion T = M at h0 ⊢
      rw [← fromRows_toRows M, periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [periodGraphInclusion, fromRows_mul, Matrix.one_mul]
    have h2 : (inducedMap T + -I • (1 : MatrixFamily (g + r) ℂ)) * (y * periodGraphInclusion T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ,
        (inducedMap T + -I • (1 : MatrixFamily (g + r) ℂ)) * y * (inducedMap T + I • (1 : MatrixFamily (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (inducedMap T + -I • 1) * y * (inducedMap T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : MatrixFamily (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : MatrixFamily (g + r) ℂ => X * (left_supplement_of_base T * fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right hIAddINeZero,
      d (y * periodGraphInclusion T), e] at h1
    have h2 := congrArg (fun X : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ => (left_supplement_of_base T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (left_supplement_of_base T)⁻¹ (left_supplement_of_base T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 hIAddINeZero)] at h2
    rw [Matrix.mul_assoc, d (y * periodGraphInclusion T), h2.2, hR, ← Matrix.mul_assoc, periodQuotient_mul_inclusion, Matrix.zero_mul]
theorem sub_I_mul_add_I_eq_zero {T : CoordinateFamily (g + r)} (h : (left_supplement_of_base T).det ≠ 0) : (inducedMap T - I • 1) * (inducedMap T + I • 1) = 0 := by
  have h1 := (ev_eq_zero_iff_sub_I_mul_mul_add_I h 1).1 (by rw [ev, Matrix.mul_one]; exact periodQuotient_mul_inclusion T)
  rwa [Matrix.mul_one] at h1

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
