/- Reading edition
Collects algebraic lemmas on casting rational matrices, functional projections,
conjugation, diagonal low and high projections, and low-eigenvector conditions for
symplectic block matrices.
-/

import P.MixedShimura.M.MonodromyAndPlaceCountingInputs
import P.Siegel.C.ConjugatedRepresentationsAndSmallQuotients
import P.Siegel.R.RealSpanTransportOfLieConditions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev cast2 (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem map_rat_cast_mul (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem map_rat_cast_matrix_mul [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (cast2 K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, map_rat_cast_mul]
omit [CharZero K] in
theorem map_mul_rat_cast2 [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * cast2 K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), map_rat_cast_mul, mul_comm (A _ _)]
omit [CharZero K] in
theorem map_sub_linear (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem map_add_linear (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem map_smul_cast (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • cast2 K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, map_rat_cast_mul, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem cast_mul5 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : cast2 K (A * B) = cast2 K A * cast2 K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem cast_sub2 (A B : Matrix m n ℚ) : cast2 K (A - B) = cast2 K A - cast2 K B := by ext; simp
omit [Algebra ℚ K] in
theorem cast_add6 (A B : Matrix m n ℚ) : cast2 K (A + B) = cast2 K A + cast2 K B := by ext; simp
omit [Algebra ℚ K] in
theorem cast_smul3 (c : ℚ) (A : Matrix m n ℚ) : cast2 K (c • A) = (c : K) • cast2 K A := by ext; simp
omit [Algebra ℚ K] in
theorem cast_injective4 {A B : Matrix m n ℚ} (h : cast2 K A = cast2 K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem cast_zero7 : cast2 K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem cast_one6 [DecidableEq n] : cast2 K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem cast_J (G : ℕ) : cast2 K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem cast_intMatrix2 {G : ℕ} (γ : SubFamily G) : cast2 K (repMatrix ℚ γ) = repMatrix K γ := by ext; simp [repMatrix]
omit [CharZero K] [Algebra ℚ K] in
theorem rat_cast_mem_base_change {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : cast2 K A ∈ baseChangeSubmodule K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem span_induction_cast {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (cast2 K A) ∈ V) : ∀ Y ∈ baseChangeSubmodule K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem mem_base_change_iff_forall_linear_map [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ baseChangeSubmodule K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := map_smul_cast l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [map_add_linear]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • cast2 K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (rat_cast_mem_base_change (h _))
theorem exists_rat_functional_one (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem mem_of_cast_mem_span [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : cast2 K A ∈ baseChangeSubmodule K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := exists_rat_functional_one K
  have e := map_smul_cast l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ mem_base_change_iff_forall_linear_map.1 h l
omit [Algebra ℚ K] in
theorem commutator_mem_span [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ baseChangeSubmodule K U, ∀ Z ∈ baseChangeSubmodule K V, Y * Z - Z * Y ∈ baseChangeSubmodule K W := fun Y hY Z hZMem =>
  span_induction_cast (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    span_induction_cast (LinearMap.mulLeft K (cast2 K A) - LinearMap.mulRight K (cast2 K A)) _ (fun B hB => by
      have := rat_cast_mem_base_change (K := K) (h A hA B hB)
      rwa [cast_sub2, cast_mul5, cast_mul5] at this) Z hZMem) Y hY
omit [CharZero K] in
theorem map_conj_linear {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : SubFamily G) (Y : MatrixFamily G K) : (conjAction3 K γ Y).map l = conjAction3 ℚ γ (Y.map l) := by
  rw [conjAction3, ← cast_intMatrix2 (K := K) γ, ← cast_intMatrix2 (K := K) γ⁻¹, map_mul_rat_cast2, map_rat_cast_matrix_mul]; rfl
omit [Algebra ℚ K] in
theorem cast_conj {G : ℕ} (γ : SubFamily G) (A : MatrixFamily G ℚ) : cast2 K (conjAction3 ℚ γ A) = conjAction3 K γ (cast2 K A) := by
  rw [conjAction3, cast_mul5, cast_mul5, cast_intMatrix2, cast_intMatrix2]; rfl
end span
theorem real_cast_mem_complex_span_iff {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    local_rules Y ∈ baseChangeSubmodule ℂ U ↔ Y ∈ baseChangeSubmodule ℝ U := by
  simp only [mem_base_change_iff_forall_linear_map]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def lieOfPredicate {G : ℕ} (P : MatrixFamily G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem commutator_mem {G : ℕ} {𝔩 : Lie G} {a b : MatrixFamily G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem mem_normalizer_iff3 {G : ℕ} {𝔩 : Lie G} {a : MatrixFamily G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def intStep {G : ℕ} (A : MatrixFamily G ℚ) (𝔪 : Lie G) : Lie G := lieOfPredicate (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨commutator_mem h.1 k.1, by convert add_mem (commutator_mem h.2 k.1) (commutator_mem h.1 k.2) using 1; noncomm_ring⟩
theorem mem_base_change_of_commutator_mem {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : MatrixFamily G ℚ} {𝔪 : Lie G} {Y : MatrixFamily G K}
    (h : Y ∈ baseChangeSubmodule K 𝔪.toSubmodule) (k : cast2 K A * Y - Y * cast2 K A ∈ baseChangeSubmodule K 𝔪.toSubmodule) : Y ∈ baseChangeSubmodule K (intStep A 𝔪).toSubmodule :=
  mem_base_change_iff_forall_linear_map.2 fun l => ⟨mem_base_change_iff_forall_linear_map.1 h l, by
    have := mem_base_change_iff_forall_linear_map.1 k l
    rwa [map_sub_linear, map_rat_cast_matrix_mul, map_mul_rat_cast2] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem conj_add3 (γ : SubFamily G) (x y : MatrixFamily G R) : conjAction3 R γ (x + y) = conjAction3 R γ x + conjAction3 R γ y := by
  simp only [conjAction3]; noncomm_ring
theorem conj_smul3 (γ : SubFamily G) (c : R) (x : MatrixFamily G R) : conjAction3 R γ (c • x) = c • conjAction3 R γ x := by simp [conjAction3]
theorem conj_zero2 (γ : SubFamily G) : conjAction3 R γ (0 : MatrixFamily G R) = 0 := by simp [conjAction3]
theorem conj_commutator (γ : SubFamily G) (x y : MatrixFamily G R) :
    conjAction3 R γ (x * y - y * x) = conjAction3 R γ x * conjAction3 R γ y - conjAction3 R γ y * conjAction3 R γ x := by rw [conjAct_sub, conjAct_mul_apply, conjAct_mul_apply]
theorem infinitesimal_symplectic_add {x y : MatrixFamily G R} (h : IsInfinitesimallySymplectic x) (k : IsInfinitesimallySymplectic y) : IsInfinitesimallySymplectic (x + y) := by
  simp only [IsInfinitesimallySymplectic, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem infSymplectic_smul (c : R) {x : MatrixFamily G R} (h : IsInfinitesimallySymplectic x) : IsInfinitesimallySymplectic (c • x) := by
  simp only [IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem infinitesimal_symplectic_zero : IsInfinitesimallySymplectic (0 : MatrixFamily G R) := by simp [IsInfinitesimallySymplectic]
end
def conjLinear {G : ℕ} {ι : Type} (σ : ι → SubFamily G) (𝔩 : Lie G) : Lie G := lieOfPredicate (fun A => ∀ i, conjAction3 ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [conj_zero2]; exact zero_mem _) (fun a b h k i => by rw [conj_add3]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [conj_smul3]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [conj_commutator]; exact commutator_mem (h i) (k i)
theorem conjugates_of_mem_iff {G : ℕ} {α : SubFamily G} {𝔩 liePrime : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ conjAction3 ℚ α A ∈ liePrime) : Siegel2.HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime := fun A => by
  rw [h A, show (intToRat α.1)⁻¹ = repMatrix ℚ α⁻¹ from castMatrix_inv_eq α]; rfl
theorem exists_conjugate_lie2 {G : ℕ} (α : SubFamily G) (𝔩 : Lie G) : ∃ liePrime, Siegel2.HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime :=
  ⟨conjLinear (fun _ : Unit => α⁻¹) 𝔩, conjugates_of_mem_iff fun A => ⟨fun h _ => by rwa [conjAct_inv_conjAct], fun h => by
    have := h (); rwa [conjAct_inv_conjAct] at this⟩⟩
theorem conj_complex_span_iff {G : ℕ} {α : SubFamily G} {𝔩 liePrime : Lie G} (h : Siegel2.HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime) (Y : MatrixFamily G ℂ) :
    Y ∈ MixedShimura2.degreeBlock 𝔩 ↔ conjAction3 ℂ α Y ∈ MixedShimura2.degreeBlock liePrime :=
  (mem_base_change_iff_forall_linear_map (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [map_conj_linear]; exact mem_iff_conj_mem_of_transport h _)
    (mem_base_change_iff_forall_linear_map (U := liePrime.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def tailIndicator (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def lowProjection : MatrixFamily (g + r) R := diagonal (Sum.elim (tailIndicator g r R) 0)
def pp : MatrixFamily (g + r) R := diagonal (Sum.elim 0 (tailIndicator g r R))
theorem indicator_mul_self2 (i : Fin (g + r)) : tailIndicator g r R i * tailIndicator g r R i = tailIndicator g r R i := by
  induction i using Fin.addCases <;> simp [tailIndicator]
theorem lowProjection_idem : lowProjection g r R * lowProjection g r R = lowProjection g r R := by
  rw [lowProjection, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [indicator_mul_self2]
theorem pp_mul_self : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [indicator_mul_self2]
theorem high_mul_low_eq_zero : pp g r R * lowProjection g r R = 0 := by
  rw [pp, lowProjection, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem low_mul_high_eq_zero : lowProjection g r R * pp g r R = 0 := by
  rw [pp, lowProjection, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem lowProjection_transpose : (lowProjection g r R)ᵀ = lowProjection g r R := diagonal_transpose _
theorem highProjection_transpose : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem toR_J2 : J (Fin (g + r)) R * lowProjection g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [lowProjection, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem J_mul_highProjection : J (Fin (g + r)) R * pp g r R = lowProjection g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [lowProjection, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem mul_vec_low_iff_mul_low_projection {A : MatrixFamily (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * lowProjection g r R = c • lowProjection g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [lowProjection, tailIndicator, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [lowProjection, tailIndicator, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [lowProjection, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [lowProjection, tailIndicator, low, diagonal_apply, e] using this
def IsSymplecticLieWithLowScalar (c : R) (A : MatrixFamily (g + r) R) : Prop := IsInfinitesimallySymplectic A ∧ A * lowProjection g r R = c • lowProjection g r R
theorem IsSymplecticLieWithLowScalar.p {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := J_mul_highProjection g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, lowProjection_transpose] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • lowProjection g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold IsInfinitesimallySymplectic at h1
  generalize c • pp g r R = P at *
  generalize c • lowProjection g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * lowProjection g r R * h1 + j * h2 * j
theorem IsSymplecticLieWithLowScalar.sub2 {c d : R} {A B : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (k : IsSymplecticLieWithLowScalar d B) : IsSymplecticLieWithLowScalar (c - d) (A - B) :=
  ⟨infSymplectic_sub h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem IsSymplecticLieWithLowScalar.add {c d : R} {A B : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (k : IsSymplecticLieWithLowScalar d B) : IsSymplecticLieWithLowScalar (c + d) (A + B) :=
  ⟨infinitesimal_symplectic_add h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem IsSymplecticLieWithLowScalar.smul {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (d : R) : IsSymplecticLieWithLowScalar (d * c) (d • A) :=
  ⟨infSymplectic_smul d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem IsSymplecticLieWithLowScalar.monoElt {c d : R} {A B : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (k : IsSymplecticLieWithLowScalar d B) : IsSymplecticLieWithLowScalar 0 (A * B - B * A) :=
  ⟨isInfinitesimallySymplectic_commutator h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem lowEigen_zero : IsSymplecticLieWithLowScalar (0 : R) (0 : MatrixFamily (g + r) R) := ⟨infinitesimal_symplectic_zero, by simp⟩
theorem lowProjection_map {S : Type} [CommRing S] (f : R →+* S) : (lowProjection g r R).map f = lowProjection g r S := by
  rw [lowProjection, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [tailIndicator]
  · simp
theorem highProjection_map {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [tailIndicator]
theorem fixesLow_iff {γ : SubFamily (g + r)} : FixesLowVectors γ ↔ γ.1 * lowProjection g r ℤ = lowProjection g r ℤ := by
  have := mul_vec_low_iff_mul_low_projection (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem cast_mul_lowProjection {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : repMatrix R γ * lowProjection g r R = lowProjection g r R := by
  have := congrArg (fun M : MatrixFamily (g + r) ℤ => M.map (Int.castRingHom R)) (fixesLow_iff.1 h)
  simp only [Matrix.map_mul, lowProjection_map] at this
  exact this
theorem fixes_low_vectors_mul {γ δ : SubFamily (g + r)} (h : FixesLowVectors γ) (k : FixesLowVectors δ) : FixesLowVectors (γ * δ) :=
  fixesLow_iff.2 (by rw [Submonoid.coe_mul, mul_assoc, fixesLow_iff.1 k, fixesLow_iff.1 h])
theorem fixes_low_inv {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : FixesLowVectors γ⁻¹ :=
  fixesLow_iff.2 (by linear_combination (norm := noncomm_ring) coe_inv_mul_coe2 γ * lowProjection g r ℤ - (γ⁻¹).1 * fixesLow_iff.1 h)
theorem fixes_low_vectors_one : FixesLowVectors (1 : SubFamily (g + r)) := fixesLow_iff.2 (one_mul _)
theorem highProjection_mul_cast {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : pp g r R * repMatrix R γ = pp g r R := by
  have h1 := cast_transpose_mul_J_mul (R := R) γ
  have h2 := congrArg transpose (cast_mul_lowProjection (R := R) h)
  have h3 := J_mul_highProjection g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, lowProjection_transpose] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize repMatrix R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * lowProjection g r R * h1
    + j * h2 * j * a
theorem IsSymplecticLieWithLowScalar.conjugate_of_fixes_low_vectors {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : IsSymplecticLieWithLowScalar c (conjAction3 R γ A) :=
  ⟨conjAct_infSymplectic _ _ h.1, by rw [conjAction3, mul_assoc, cast_mul_lowProjection (fixes_low_inv k), mul_assoc, h.2, mul_smul_comm, cast_mul_lowProjection k]⟩
theorem restrict_sub (A B : MatrixFamily (g + r) R) : castBlock (A - B) = castBlock A - castBlock B := rfl
theorem restrict_add (A B : MatrixFamily (g + r) R) : castBlock (A + B) = castBlock A + castBlock B := rfl
theorem restrict_smul2 (c : R) (A : MatrixFamily (g + r) R) : castBlock (c • A) = c • castBlock A := rfl
theorem projection_one : castBlock (1 : MatrixFamily (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem projection_mul_of_intertwines {A B X Y : MatrixFamily (g + r) R} (h : A * lowProjection g r R = lowProjection g r R * X) (k : pp g r R * B = Y * pp g r R) :
    castBlock (A * B) = castBlock A * castBlock B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [lowProjection, tailIndicator] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, tailIndicator] using this
  simp [castBlock, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem restrict_mul_of_lowEigen {c d : R} {A B : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (k : IsSymplecticLieWithLowScalar d B) : castBlock (A * B) = castBlock A * castBlock B :=
  projection_mul_of_intertwines (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem eq_block_decomp_of_restrict_zero {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) (k : castBlock A = 0) :
    A = A * pp g r R + lowProjection g r R * A - lowProjection g r R * A * pp g r R := by
  have e : (1 - pp g r R - lowProjection g r R) * A * (1 - pp g r R - lowProjection g r R) = 0 := by
    rw [pp, lowProjection, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [tailIndicator]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : lowProjection g r R * (A * lowProjection g r R) = A * lowProjection g r R := by rw [h.2, mul_smul_comm, lowProjection_idem]
  have a2 : pp g r R * (A * lowProjection g r R) = 0 := by rw [h.2, mul_smul_comm, high_mul_low_eq_zero, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, pp_mul_self]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem restrict_conj {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {γ₀ : SubFamily g} (e : γ₀.1 = castBlock γ.1) :
    castBlock (conjAction3 R γ A) = conjAction3 R γ₀ (castBlock A) := by
  have e1 : repMatrix R γ₀ = castBlock (repMatrix R γ) := by rw [repMatrix, e]; rfl
  have h1 : castBlock (conjAction3 R γ A * repMatrix R γ) = castBlock (conjAction3 R γ A) * repMatrix R γ₀ :=
    e1 ▸ projection_mul_of_intertwines (X := c • 1) (Y := 1) (by simp [(h.conjugate_of_fixes_low_vectors k).2]) (by simp [highProjection_mul_cast k])
  have h2 : castBlock (repMatrix R γ * A) = repMatrix R γ₀ * castBlock A :=
    e1 ▸ projection_mul_of_intertwines (X := 1) (Y := -(c • 1)) (by simp [cast_mul_lowProjection k]) (by simp [h.p])
  have h3 : conjAction3 R γ A * repMatrix R γ = repMatrix R γ * A := by rw [conjAction3, mul_assoc, castMatrix_inv_mul2, mul_one]
  rw [h3, h2] at h1
  generalize castBlock (conjAction3 R γ A) = X at *
  rw [conjAction3, h1, mul_assoc, castMatrix_mul_inv, mul_one]
end par
theorem block_condition_iff_decomposition {A : MatrixFamily (g + r) ℚ} : IsParabolicInfinitesimal A ↔ ∃ c, IsSymplecticLieWithLowScalar c A := by simp only [IsParabolicInfinitesimal, IsSymplecticLieWithLowScalar, mul_vec_low_iff_mul_low_projection, exists_and_left]

end MixedShimura2.Special2.G
