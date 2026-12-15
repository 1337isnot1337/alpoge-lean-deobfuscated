/- Reading edition
Develops casting of rational matrices to real and complex spans, integer linear pairings
with denominator lower bounds and norm upper bounds, and an alternating symplectic
bilinear form preserving integrality.
-/

import P.MixedShimura.A.ArcReductionHypothesesAndStatements
import P.Siegel.K.KroneckerAdjointActionAndEntryBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G
section
variable {m n k : Type}
def ratMatrixToComplex3 (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem of_real_matrix_real_matrix (x : Matrix m n ℚ) : local_rules (realMatrix x) = ratMatrixToComplex3 x := by ext; simp [local_rules, realMatrix, ratMatrixToComplex3]
theorem of_real_matrix_add (x y : Matrix m n ℝ) : local_rules (x + y) = local_rules x + local_rules y := by ext; simp [local_rules]
theorem of_real_matrix_sub (x y : Matrix m n ℝ) : local_rules (x - y) = local_rules x - local_rules y := by ext; simp [local_rules]
theorem of_real_matrix_smul (a : ℝ) (x : Matrix m n ℝ) : local_rules (a • x) = (a : ℂ) • local_rules x := by ext; simp [local_rules]
theorem of_real_matrix_mul4 [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : local_rules (x * y) = local_rules x * local_rules y :=
  Matrix.map_mul (f := ofRealHom)
theorem rat_matrix_to_complex_add (x y : Matrix m n ℚ) : ratMatrixToComplex3 (x + y) = ratMatrixToComplex3 x + ratMatrixToComplex3 y := by ext; simp [ratMatrixToComplex3]
theorem rat_matrix_to_complex_sub2 (x y : Matrix m n ℚ) : ratMatrixToComplex3 (x - y) = ratMatrixToComplex3 x - ratMatrixToComplex3 y := by ext; simp [ratMatrixToComplex3]
theorem rat_matrix_to_complex_smul (a : ℚ) (x : Matrix m n ℚ) : ratMatrixToComplex3 (a • x) = (a : ℂ) • ratMatrixToComplex3 x := by ext; simp [ratMatrixToComplex3]
theorem rat_matrix_to_complex_mul2 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : ratMatrixToComplex3 (x * y) = ratMatrixToComplex3 x * ratMatrixToComplex3 y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem real_matrix_add (x y : Matrix m n ℚ) : realMatrix (x + y) = realMatrix x + realMatrix y := by ext; simp [realMatrix]
theorem real_matrix_sub (x y : Matrix m n ℚ) : realMatrix (x - y) = realMatrix x - realMatrix y := by ext; simp [realMatrix]
theorem real_matrix_mul [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : realMatrix (x * y) = realMatrix x * realMatrix y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem rat_cast_mem_scalar_extension2 (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ baseChangeSubmodule K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem linear_map_mem_of_mem_scalar_extension {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ baseChangeSubmodule K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem complexify_mem_rationalSpan {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ baseChangeSubmodule ℝ U) : local_rules y ∈ baseChangeSubmodule ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (of_real_matrix_real_matrix x).symm ▸ rat_cast_mem_scalar_extension2 ℂ hx
  | zero => exact (show local_rules (0 : Matrix m n ℝ) = 0 by ext; simp [local_rules]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [of_real_matrix_add]; exact add_mem a b
  | smul a _ _ b => rw [of_real_matrix_smul]; exact Submodule.smul_mem _ _ b
theorem mem_rationalSpan_top [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ baseChangeSubmodule ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (rat_cast_mem_scalar_extension2 ℂ trivial)
def integerPairing [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := prob l
  map_add' x y := by simp [prob, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [prob, Finset.mul_sum, mul_left_comm]
theorem integerPairing_ratCast [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : integerPairing l (ratMatrixToComplex3 x) = (prob l x : ℚ) := by
  change prob l (ratMatrixToComplex3 x) = _
  simp [prob, ratMatrixToComplex3]
theorem integerPairing_eq_zero_on_span [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, prob l y = 0) :
    ∀ y ∈ baseChangeSubmodule ℂ U, integerPairing l y = 0 :=
  linear_map_mem_of_mem_scalar_extension (integerPairing l) ⊥ fun x hx => (integerPairing_ratCast l x).trans (by rw [h x hx, Rat.cast_zero])
def Support2 (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem Support2.map (z : Matrix m n ℤ) : Support2 (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem Support2.add {x y : Matrix m n ℚ} (h : Support2 x) (h' : Support2 y) : Support2 (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem Support2.sub2 {x y : Matrix m n ℚ} (h : Support2 x) (h' : Support2 y) : Support2 (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem Support2.smul {x : Matrix m n ℚ} (h : Support2 x) (q : ℕ) : Support2 ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem Support2.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : Support2 x) (h' : Support2 y) : Support2 (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem one_le_denom_mul_norm_pairing [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : Support2 ((d : ℚ) • x))
    (h0 : prob l x ≠ 0) : 1 ≤ d * ‖integerPairing l (ratMatrixToComplex3 x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * prob l x ∈ (Int.castRingHom ℚ).range := by
    simp only [prob, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * prob l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (prob l x : ℚ) := by exact_mod_cast hz'
  rw [integerPairing_ratCast, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem linearApproach_mono_pow {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : Control (X ^ a) x) (hab : a ≤ b) : Control (X ^ b) x :=
  bound_mono8 h (pow_le_pow_right₀ (by linarith) hab)
theorem pow_add_self_le_pow_succ (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem matrix_mul_pow_bound [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : Control (X ^ a) x) (h' : Control (X ^ b) y) : Control (X ^ (a + b + 1)) (x * y) :=
  bound_mono8 (coeff_degree_bound_mul h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem linearApproach_sum {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, Control (X ^ a) (x i)) : Control (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem norm_integerPairing_le [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : Control X l) (h' : Control μ x) :
    ‖integerPairing l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def EntrywiseHolomorphicAlongFamilies (F : CoordinateFamily (g + r) → Matrix m n ℂ) : Prop := ∀ i j, IsHolomorphicAlongFamilies fun T => F T i j
theorem EntrywiseHolomorphicAlongFamilies.const (x : Matrix m n ℂ) : EntrywiseHolomorphicAlongFamilies fun _ : CoordinateFamily (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem EntrywiseHolomorphicAlongFamilies.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : EntrywiseHolomorphicAlongFamilies fun T : CoordinateFamily (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : CoordinateFamily (g + r) → Matrix m n ℂ}
theorem EntrywiseHolomorphicAlongFamilies.add (h : EntrywiseHolomorphicAlongFamilies F) (h' : EntrywiseHolomorphicAlongFamilies F') : EntrywiseHolomorphicAlongFamilies fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem EntrywiseHolomorphicAlongFamilies.sub2 (h : EntrywiseHolomorphicAlongFamilies F) (h' : EntrywiseHolomorphicAlongFamilies F') : EntrywiseHolomorphicAlongFamilies fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem EntrywiseHolomorphicAlongFamilies.smul (h : EntrywiseHolomorphicAlongFamilies F) (c : ℂ) : EntrywiseHolomorphicAlongFamilies fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem EntrywiseHolomorphicAlongFamilies.translateWitt (h : EntrywiseHolomorphicAlongFamilies F) : EntrywiseHolomorphicAlongFamilies fun T => (F T)ᵀ := fun i j => h j i
theorem EntrywiseHolomorphicAlongFamilies.mul [Fintype n] {F' : CoordinateFamily (g + r) → Matrix n k ℂ} (h : EntrywiseHolomorphicAlongFamilies F) (h' : EntrywiseHolomorphicAlongFamilies F') : EntrywiseHolomorphicAlongFamilies fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem EntrywiseHolomorphicAlongFamilies.sum2 {ι : Type} [Fintype ι] {F : ι → CoordinateFamily (g + r) → Matrix m n ℂ} (h : ∀ i, EntrywiseHolomorphicAlongFamilies (F i)) :
    EntrywiseHolomorphicAlongFamilies fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem EntrywiseHolomorphicAlongFamilies.prob [Fintype m] [Fintype n] (h : EntrywiseHolomorphicAlongFamilies F) (l : Matrix m n ℤ) : IsHolomorphicAlongFamilies fun T => integerPairing l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem map_J2 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem map_symplectic_bracket2 (f : R →+* S) (p q : MixedShimura2.IsPowerProductForm g r R) : (scaledBoxBudget p q).map f = scaledBoxBudget (p.map f) (q.map f) := by
  rw [scaledBoxBudget, scaledBoxBudget, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J2,
    transpose_map, transpose_map]
theorem map_block_matrix_action (f : R →+* S) (P : Fin r → Fin r → MatrixFamily g R) (x : MixedShimura2.IsPowerProductForm g r R) :
    (blockMatrixAction P x).map f = blockMatrixAction (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [blockMatrixAction, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def symplecticBracket (R : Type) [Field R] : MixedShimura2.IsPowerProductForm g r R →ₗ[R] MixedShimura2.IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun a b c => by simp only [scaledBoxBudget, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [scaledBoxBudget, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [scaledBoxBudget, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [scaledBoxBudget, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem bracket_eq_bilinear_apply (p q : MixedShimura2.IsPowerProductForm g r R) : scaledBoxBudget p q = symplecticBracket R p q := rfl
theorem bracket_self3 (p : MixedShimura2.IsPowerProductForm g r R) : symplecticBracket R p p = 0 := sub_self _
theorem bracket_eq_zero_of_pairing_eq_zero {p q : MixedShimura2.IsPowerProductForm g r R} (h : pᵀ * J (Fin g) R * q = 0) : symplecticBracket R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← bracket_eq_bilinear_apply, scaledBoxBudget, h, this, sub_zero]
theorem bracket_symplectic_invariant {γ : MatrixFamily g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : MixedShimura2.IsPowerProductForm g r R) :
    symplecticBracket R (γ * p) (γ * q) = symplecticBracket R p q := by
  have e : ∀ p q : MixedShimura2.IsPowerProductForm g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← bracket_eq_bilinear_apply, ← bracket_eq_bilinear_apply, scaledBoxBudget, scaledBoxBudget, e, e]
def weightedCopiesLinear (P : Fin r → Fin r → MatrixFamily g R) : MixedShimura2.IsPowerProductForm g r R →ₗ[R] MixedShimura2.IsPowerProductForm g r R where
  toFun := blockMatrixAction P
  map_add' x y := by simp only [blockMatrixAction, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [blockMatrixAction, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem fromRows_symplectic_pairing {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem bracket_mem_complex_span {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, scaledBoxBudget v v' ∈ L) {p q}
    (hp : p ∈ baseChangeSubmodule ℂ U) (hq : q ∈ baseChangeSubmodule ℂ U) : symplecticBracket ℂ p q ∈ baseChangeSubmodule ℂ L := by
  refine linear_map_mem_of_mem_scalar_extension (symplecticBracket ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine linear_map_mem_of_mem_scalar_extension _ _ (fun x hx => ?_) p hp
  have e : ratMatrixToComplex3 (scaledBoxBudget x y) = scaledBoxBudget (ratMatrixToComplex3 x) (ratMatrixToComplex3 y) := map_symplectic_bracket2 (Rat.castHom ℂ) x y
  have := rat_cast_mem_scalar_extension2 ℂ (h x hx y hy)
  change ratMatrixToComplex3 _ ∈ _ at this
  rw [e] at this
  exact this
theorem supportedOn_altBilinear {p q : MixedShimura2.IsPowerProductForm g r ℚ} (hp : Support2 p) (hq : Support2 q) : Support2 (symplecticBracket ℚ p q) := by
  have hJProp : Support2 (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((Support2.mul (fun i j => hq j i) hJProp).mul hp).sub2 ((Support2.mul (fun i j => hp j i) hJProp).mul hq)

end MixedShimura2.Special2.MainReduction3
