/- Reading edition
Realizes a finite-dimensional rational Lie algebra by structure constants, proves
rational-to-real casting respects products and adjoint maps, and transports period-domain
membership along Lie-compatible inclusion and projection matrices.
-/

import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.T.TopLevelFrameAndLiftSpecifications

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.U
open Matrix Module PureShimura2.L NormedSpace
variable {n m k : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {L'' : LieLattice2 k}

theorem exists_lieLattice_of_bracket {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : LieLattice2 (finrank ℚ V)) (e : V ≃ₗ[ℚ] Vec2 (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] SquareMatrix (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have hMulVecEquiv : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, ← map_sub, j]
  · rw [← hMulVecEquiv, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem localShiftPoint : FrobHodgeFrameDivisibility := fun 𝔤 _ _ _ =>
  ⟨_, exists_lieLattice_of_bracket (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def hqMem3 {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def padicVal (x : Vec2 n ℚ) : Vec2 n R := fun i => x i
variable {R}
theorem castMatrix_mul6 (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : hqMem3 R (α * β) = hqMem3 R α * hqMem3 R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem castMatrix_one4 : hqMem3 R (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem ratCastMatrix_zero : hqMem3 R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem ratCastMatrix_sum {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : hqMem3 R (∑ i, f i) = ∑ i, hqMem3 R (f i) :=
  Matrix.ext fun a b => by simp [hqMem3, Matrix.sum_apply]
theorem ratCastMatrix_mulVec (α : Matrix (Fin m) (Fin n) ℚ) (x : Vec2 n ℚ) : hqMem3 R α *ᵥ padicVal R x = padicVal R (α *ᵥ x) :=
  funext fun i => by simp [hqMem3, padicVal, mulVec, dotProduct]
theorem ad_ratCast_eq_ratCastMatrix_ad (x : Vec2 n ℚ) : ad L R (padicVal R x) = hqMem3 R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, hqMem3, padicVal, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : Vec2 c R) :
    hqMem3 R A * ad L R (hqMem3 R S *ᵥ y) * hqMem3 R B = hqMem3 R A' * ad L' R (hqMem3 R S' *ᵥ y) * hqMem3 R B' := by
  induction ((mem_span_iff_functionals (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (hqMem3 R) (h x)
    simp only [castMatrix_mul6, ← ad_ratCast_eq_ratCastMatrix_ad, ← ratCastMatrix_mulVec] at this
    exact this
  | zero => simp [ad_zero]
  | add x z _ _ a b => simp only [mulVec_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def IsAdjointIntertwiner {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem IsAdjointIntertwiner.splitting_map {α : Matrix (Fin m) (Fin n) ℚ} (h : IsAdjointIntertwiner L L' α) : IsAdjointIntertwiner L L' (hqMem3 R α) := fun y => by
  simpa only [castMatrix_one4, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem IsAdjointIntertwiner.monoElt {α : Matrix (Fin m) (Fin n) R} (h : IsAdjointIntertwiner L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem IsAdjointIntertwiner.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : IsAdjointIntertwiner L L' α) (h' : IsAdjointIntertwiner L' L'' β) :
    IsAdjointIntertwiner L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure Condition {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  consequence_of_common_and_shared : IsAdjointIntertwiner L L' π
variable (R) in
theorem Condition.splitting_map {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : Condition L L' ι π) : Condition L L' (hqMem3 R ι) (hqMem3 R π) :=
  ⟨by rw [← castMatrix_mul6, h.one, castMatrix_one4], fun y => by
    simpa only [castMatrix_one4, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.consequence_of_common_and_shared.splitting_map R⟩
end

namespace Condition
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : Condition L L' ι π)
include h
theorem stack (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem ad_intertwine : IsAdjointIntertwiner L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem arithmeticAction_inv_apply2 (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, ad_mul_vec_antisymm, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, neg_neg, mulVec_mulVec]
theorem ackermann_bound_add_one_le_of_lt : ιᵀ * killingMatrix2 L R = killingMatrix2 L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * killingMatrix2 L R) *ᵥ v = u ⬝ᵥ (killingMatrix2 L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_eq_trace_ad_mul, ← mulVec_mulVec, killing_eq_trace_ad_mul, h.inc, Matrix.mul_assoc,
      h.consequence_of_common_and_shared, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem scale2 (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.consequence_of_common_and_shared, pow_succ, Matrix.mul_assoc]
theorem extendModuli (x) : ιᵀ * -(killingMatrix2 L R * twistMatrix L x) = -(killingMatrix2 L' R * twistMatrix L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.ackermann_bound_add_one_le_of_lt, Matrix.mul_assoc, Matrix.mul_assoc, twistMatrix, twistMatrix, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.scale2, Matrix.mul_one, Matrix.one_mul]
end Condition

theorem Condition.point2 {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : Condition L L' ι π) {y : Vec2 n ℝ} (a : y ∈ periodPoints2 L) : π *ᵥ y ∈ periodPoints2 L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.scale2 y 3)
    simp only [a.1, Matrix.mul_neg, h.consequence_of_common_and_shared y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.stack)
    change (ιᵀ * -(killingMatrix2 L ℝ * twistMatrix L y) * ι).PosDef at this
    rwa [h.extendModuli, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem mem_periodPoints_of_projections {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, LieLattice2 (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, Condition L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : Vec2 n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ periodPoints2 (L' j)) : y ∈ periodPoints2 L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).scale2, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).consequence_of_common_and_shared, Matrix.neg_mul]
  · have q : -(killingMatrix2 L ℝ * twistMatrix L y) = ∑ j, (π j)ᴴ * -(killingMatrix2 (L' j) ℝ * twistMatrix (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(killingMatrix2 L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).extendModuli, Matrix.mul_assoc]; rfl
    change (-(killingMatrix2 L ℝ * twistMatrix L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem map_mem_hermitianDomain {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ periodPoints2 L, α *ᵥ y ∈ periodPoints2 L') {J y : Vec2 n ℝ} (b : y ∈ hermitianDomain2 L J) :
    α *ᵥ y ∈ hermitianDomain2 L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem intertwine_exp {φ : Matrix (Fin m) (Fin n) ℝ} {A : SquareMatrix n ℝ} {B : SquareMatrix m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem IsAdjointIntertwiner.complexDimension2 (hc : Lie.Comparison2) {α : Matrix (Fin m) (Fin n) ℝ} (h : IsAdjointIntertwiner L L' α) {J y : Vec2 n ℝ} (a : α *ᵥ J ∈ periodPoints2 L') (b : y ∈ hermitianDomain2 L J) :
    α *ᵥ y ∈ hermitianDomain2 L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, intertwine_exp (h Y), ← mulVec_mulVec]
  exact exp_ad_mem_hermitianDomain _ (mem_connectedComponentIn a)
end PureShimura2.Top.U
