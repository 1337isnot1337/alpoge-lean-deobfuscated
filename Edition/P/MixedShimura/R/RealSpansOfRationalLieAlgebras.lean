/- Reading edition
Develops base-change spans of rational matrix spaces, proving closure under products and
commutators, trace identities with the symplectic form, positivity of trace forms, and
complementary idempotents for Lie subalgebras.
-/

import P.MixedShimura.F.FrameNormalizerHullProperties
import P.Siegel.E.EigenvalueBoundsForIntegerMatrices
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def leftMulLinearMap (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def rightMulLinearMap (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem mul_mem_span_of_mul_mem {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ baseChangeSubmodule K U, ∀ z ∈ baseChangeSubmodule K V, Y * z ∈ baseChangeSubmodule K W := fun Y hY z hz =>
  span_induction_cast (rightMulLinearMap z) _ (fun A hA => span_induction_cast (leftMulLinearMap (cast2 K A)) _ (fun b hb => by
    have := rat_cast_mem_base_change (K := K) (h A hA b hb)
    rwa [cast_mul5] at this) z hz) Y hY
theorem trace_ratCast (A : Matrix n n ℚ) : (cast2 K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem map_cast_mem_of_mem_span {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (cast2 K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (cast2 K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [cast_zero7, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [cast_add6, map_add]; exact add_mem a b
  | smul c x _ a => rw [cast_smul3, map_smul]; exact V.smul_mem _ a
theorem eq_zero_of_trace_posDef_eq_zero [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem commutator_mem_realSpan3 {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ project2 U, ∀ Z ∈ project2 V, Y * Z - Z * Y ∈ project2 W :=
  commutator_mem_span (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : coefficientNorm2) {τ : CoordinateFamily g} {κ : Type} [Fintype κ]
include l1
theorem eq_zero_of_symplectic_trace_orthogonal (hτ : τ ∈ siegelProof g) {W : Submodule ℚ (Matrix (SymplecticIndex g) κ ℚ)} (hW : ∀ w ∈ W, hcLe2 τ * cast2 ℝ w ∈ baseChangeSubmodule ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((cast2 ℝ x)ᵀ * J (Fin g) ℝ * (hcLe2 τ * cast2 ℝ x)).trace = 0 :=
    span_induction_cast (traceLinearMap κ ℝ ℝ ∘ₗ leftMulLinearMap ((cast2 ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := trace_ratCast (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, cast_mul5, cast_mul5, cast_J, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine cast_injective4 (K := ℝ) ((eq_zero_of_trace_posDef_eq_zero ((l1 g).1 τ hτ).2.2.1 ?_).trans cast_zero7.symm)
  rw [extendModuli, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem exists_scaled_trace_projection {𝒰 : Lie g} (hn : Siegel2.TorsionMatrixCompatibility 𝒰 τ) {B : Submodule ℚ (Matrix (SymplecticIndex g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, hcLe2 τ * cast2 ℝ w ∈ baseChangeSubmodule ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := mul_mem_span_of_mul_mem (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, hcLe2 τ * cast2 ℝ w ∈ baseChangeSubmodule ℝ W := map_cast_mem_of_mem_span (leftMulLinearMap (hcLe2 τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (rat_cast_mem_base_change hw)) (m _ (rat_cast_mem_base_change hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change hcLe2 τ * (cast2 ℝ x * cast2 ℝ w) - cast2 ℝ x * (hcLe2 τ * cast2 ℝ w) + cast2 ℝ x * (hcLe2 τ * cast2 ℝ w) ∈ baseChangeSubmodule ℝ W at this
    rw [sub_add_cancel] at this
    rw [cast_mul5]; exact this)
  let symplecticForm : LinearMap.BilinForm ℚ (Matrix (SymplecticIndex g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have hFormRefl : symplecticForm.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) hFormRefl).2 (Submodule.disjoint_def.2 fun x hx ho =>
    eq_zero_of_symplectic_trace_orthogonal l1 hn.1 hW hx fun w hw => hFormRefl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, hb1Mem, b₂, hb2Mem, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, hb1Mem, fun x hx => eq_zero_of_symplectic_trace_orthogonal l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le hb1Mem))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    hFormRefl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 hb2Mem _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure IsSupportProjection (𝒰 : Lie g) (ε : MatrixFamily g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ project2 𝒰, cast2 ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (SymplecticIndex g) κ ℝ), (∀ x ∈ 𝒰, cast2 ℝ x * b = 0) → cast2 ℝ ε * b = 0
  comm : ∀ A : MatrixFamily g ℚ, (∀ y ∈ project2 𝒰, cast2 ℝ A * y - y * cast2 ℝ A ∈ project2 𝒰) → A * ε = ε * A
theorem exists_support_projection (l1 : coefficientNorm2) {τ : CoordinateFamily g} {𝒰 : Lie g} (hn : Siegel2.TorsionMatrixCompatibility 𝒰 τ) : ∃ ε, IsSupportProjection 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := exists_scaled_trace_projection l1 hn (κ := SymplecticIndex g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => mem_base_change_iff_forall_linear_map.2 fun _ => trivial) 1 trivial
  have hLeftAnnihil : ∀ (κ : Type) (Y : Matrix κ (SymplecticIndex g) ℝ), (∀ x ∈ 𝒰, Y * cast2 ℝ x = 0) → Y * cast2 ℝ ε = 0 := fun κ Y h =>
    map_cast_mem_of_mem_span (leftMulLinearMap Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * cast2 ℝ (x * w) = 0
      rw [cast_mul5, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have hIndexJ := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold IsInfinitesimallySymplectic at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := cast_injective4 (K := ℝ) (by
    rw [cast_mul5, cast_zero7]; exact hLeftAnnihil _ _ fun x hx => by rw [← cast_mul5, a1 x hx, cast_zero7])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ project2 𝒰, (1 - cast2 ℝ ε) * y = 0 := linearMap_mem_of_realSpan (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * cast2 ℝ x = 0
    rw [← cast_one6, ← cast_sub2, ← cast_mul5, ← cast_zero7]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + hIndexJ * (1 - ε) * x
  have hMulComplZero : ∀ y ∈ project2 𝒰, y * (1 - cast2 ℝ ε) = 0 := linearMap_mem_of_realSpan (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change cast2 ℝ x * _ = 0
    rw [← cast_one6, ← cast_sub2, ← cast_mul5, e2 x hx, cast_zero7]
  have hRightAnnihil : ∀ (κ : Type) (b : Matrix (SymplecticIndex g) κ ℝ), (∀ x ∈ 𝒰, cast2 ℝ x * b = 0) → cast2 ℝ ε * b = 0 := fun κ b h => by
    have := hLeftAnnihil κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (infSymplectic_cast (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← cast_J, ← cast_mul5, ← adj, cast_mul5, cast_J, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, hRightAnnihil, fun A h => cast_injective4 (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + hIndexJ * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have b1 := hLeftAnnihil _ ((1 - cast2 ℝ ε) * cast2 ℝ A) fun x hx => by
      have m : cast2 ℝ x ∈ project2 𝒰 := toR_mem_span hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * cast2 ℝ A
    have b2 := hRightAnnihil _ (cast2 ℝ A * (1 - cast2 ℝ ε)) fun x hx => by
      have m : cast2 ℝ x ∈ project2 𝒰 := toR_mem_span hx
      linear_combination (norm := noncomm_ring) cast2 ℝ A * hMulComplZero _ m - hMulComplZero _ (h _ m)
    rw [cast_mul5, cast_mul5]
    linear_combination (norm := noncomm_ring) b1 - b2

theorem trace_form_nonpos_of_comm (l1 : coefficientNorm2) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {z : MatrixFamily g ℝ} (h : z * hcLe2 τ = hcLe2 τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := trace_mul_pos a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have hIndexJ := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(hcLe2 τ * J (Fin g) ℝ)) (by
    unfold extendModuli; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - hIndexJ), transpose_transpose,
    show zᵀ * extendModuli τ * z * -(hcLe2 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold extendModuli
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * hcLe2 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem trace_J_mul_J (x : MatrixFamily g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem exists_trace_orthogonal_centralizer_part (l1 : coefficientNorm2) (overflow_le_bucket_capacity : SpecialLieStructure) {𝔩 : Lie g} {τ : CoordinateFamily g} (hn : Siegel2.TorsionMatrixCompatibility 𝔩 τ) {X : MatrixFamily g ℝ}
    (h : ∀ Y ∈ project2 𝔩, X * Y - Y * X ∈ project2 𝔩) : ∃ z, X - z ∈ project2 𝔩 ∧ (∀ Y ∈ project2 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (hcLe2 τ * X + X * hcLe2 τ = 0 → hcLe2 τ * z + z * hcLe2 τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, hAux, -, hTail⟩ := overflow_le_bucket_capacity g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (hAux N).1 a3
  obtain ⟨b1, b2, hIndexBound, hVanishing⟩ := hTail N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize map_mem2 (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (project2 𝔩).smul_mem (N : ℝ)⁻¹ (b1 X)
  have hBracketSum := commutator_mem_realSpan3 (U := 𝔩) fun _ a _ b => commutator_mem a b
  have o : ∀ Y ∈ project2 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, hIndexBound, b2 Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z hZMem => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (hBracketSum _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (hBracketSum Y hY Z hZMem)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : hcLe2 τ * ((2⁻¹ : ℝ) • (X * hcLe2 τ)) - (2⁻¹ : ℝ) • (X * hcLe2 τ) * hcLe2 τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show hcLe2 τ * (X * hcLe2 τ) - X * hcLe2 τ * hcLe2 τ = X + X by
        linear_combination (norm := noncomm_ring) k * hcLe2 τ - 2 * X * s]
      module
    have e2 := hVanishing ((2⁻¹ : ℝ) • (X * hcLe2 τ))
    rw [e1] at e2
    have hAnticomm : hcLe2 τ * e X + e X * hcLe2 τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * hcLe2 τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, hAnticomm]; simp
theorem compatible_of_admissible4 {𝔪 : Lie g} {τ : CoordinateFamily g} (h : Siegel2.IsAdmissibleExtension 𝔪 τ) : Siegel2.TorsionMatrixCompatibility 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => commutator_mem_realSpan3 (fun _ a _ b => commutator_mem a b) _ h.2.2 _ (toR_mem_span hA)⟩
theorem mem_of_square_zero_mem_normalizer (l1 : coefficientNorm2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) {𝔪 : Lie g} {τ : CoordinateFamily g} (h : Siegel2.IsAdmissibleExtension 𝔪 τ) {x : MatrixFamily g ℚ} (x1 : IsInfinitesimallySymplectic x)
    (hxSq : x * x = 0) (hxNorm : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, hTraceBounds, topGram, -⟩ := exists_trace_orthogonal_centralizer_part l1 overflow_le_bucket_capacity (compatible_of_admissible4 h) (commutator_mem_realSpan3 (fun _ a => mem_normalizer_iff3.1 a) (cast2 ℝ x) (toR_mem_span hxNorm))
  have s := infSymplectic_sub (infSymplectic_cast (K := ℝ) x1) (isInfinitesimallySymplectic_of_mem_span2 locUnif h.2.1 hTraceBounds)
  rw [sub_sub_cancel] at s
  have hSquareZero : cast2 ℝ x * cast2 ℝ x = 0 := by rw [← cast_mul5, hxSq, cast_zero7]
  obtain ⟨c1, c2⟩ := topGram _ hTraceBounds
  have t : (z * cast2 ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * hSquareZero - z * c1 * cast2 ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (trace_form_nonpos_of_comm l1 h.1 (topGram _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, trace_J_mul_J, c2, neg_zero])
  rw [this, sub_zero] at hTraceBounds
  exact mem_of_cast_mem_span (U := 𝔪.toSubmodule) hTraceBounds
theorem norm2 (locUnif : LocalUniformization) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {A : MatrixFamily g ℚ} (h : cast2 ℝ A * hcLe2 τ - hcLe2 τ * cast2 ℝ A ∈ project2 (Siegel2.partner τ)) :
    A ∈ (Siegel2.partner τ).normalizer := mem_normalizer_iff3.2 fun _ hb =>
  (((locUnif g).2.2.2.2 τ hτ).2 (intStep A (Siegel2.partner τ)) (mem_base_change_of_commutator_mem ((locUnif g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem mem_of_anticomm_complex_structure {𝔪 : Lie g} {j Y : MatrixFamily g ℝ} (s : j * j = -1) (hj : j ∈ project2 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ project2 𝔪) : Y ∈ project2 𝔪 := by
  refine ((project2 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert commutator_mem_realSpan3 (fun _ a _ b => commutator_mem a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem eq_zero_of_add_self_eq_zero {A : MatrixFamily g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem square_zero_mul_anticommutant_eq_zero (l1 : coefficientNorm2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) {𝒰 : Lie g} {τ : CoordinateFamily g} (hn : Siegel2.TorsionMatrixCompatibility 𝒰 τ) {Y x : MatrixFamily g ℝ}
    (a : hcLe2 τ * Y + Y * hcLe2 τ = 0) (c : ∀ y ∈ project2 𝒰, Y * y = y * Y) (hx : x ∈ project2 𝒰) (hxSq : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (overflow_le_bucket_capacity g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have hInIdeal := c _ (commutator_mem_of_span2 hn.2.2 x hx)
  have hRouting := isInfinitesimallySymplectic_of_mem_span2 locUnif hn.2.1 (sub_mem hx m)
  unfold IsInfinitesimallySymplectic at hRouting
  have p0 : (x + hcLe2 τ * x * hcLe2 τ) * Y = 0 := eq_zero_of_add_self_eq_zero (by
    generalize hcLe2 τ = j at *
    linear_combination (norm := noncomm_ring) j * hInIdeal - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have hCommutes : (x - hcLe2 τ * x * hcLe2 τ) * hcLe2 τ = hcLe2 τ * (x - hcLe2 τ * x * hcLe2 τ) := by
    linear_combination (norm := noncomm_ring) s * x * hcLe2 τ - hcLe2 τ * x * s
  have hSqMulZero : (x - hcLe2 τ * x * hcLe2 τ) * (x - hcLe2 τ * x * hcLe2 τ) * Y = 0 := by
    generalize hcLe2 τ * x * hcLe2 τ = u at *
    linear_combination (norm := noncomm_ring) 4 * hxSq * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have hMulZero : (x - hcLe2 τ * x * hcLe2 τ) * Y = 0 := eq_zero_of_trace_posDef_eq_zero a3 (by
    generalize x - hcLe2 τ * x * hcLe2 τ = k at *
    rw [← trace_zero (SymplecticIndex g) ℝ, transpose_mul, extendModuli]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * hCommutes * k * Y + Yᵀ * J (Fin g) ℝ * hcLe2 τ * hSqMulZero
      - Yᵀ * hRouting * hcLe2 τ * k * Y)
  exact eq_zero_of_add_self_eq_zero (by linear_combination (norm := noncomm_ring) p0 + hMulZero)

end MixedShimura2.Special2.G
