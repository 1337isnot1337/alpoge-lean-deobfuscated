/- Reading edition
Develops 2×2 block decomposition of doubled matrices, including extraction, block-diagonal
assembly and products. It also proves conjugate-combination identities for commutators
with differences of period matrices under paired monodromy.
-/

import P.MixedShimura.F.FrameNormalizerHullProperties
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def EuclideanPlane (g r : ℕ) : SymplecticIndex (g + r) ⊕ SymplecticIndex (g + r) ≃ SymplecticIndex ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((blockIndexEquiv g r g r).sumCongr (blockIndexEquiv g r g r))
def chartData4 (s : Bool) (a : SymplecticIndex (g + r)) : SymplecticIndex ((g + g) + (r + r)) := EuclideanPlane g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def block3 (s t : Bool) (Y : MatrixFamily ((g + g) + (r + r)) R) : MatrixFamily (g + r) R := Y.submatrix (chartData4 s) (chartData4 t)
def ofBoolBlocks (Y : Bool → Bool → MatrixFamily (g + r) R) : MatrixFamily ((g + g) + (r + r)) R :=
  reindex (EuclideanPlane g r) (EuclideanPlane g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem block_from_blocks (s t : Bool) (Y : Bool → Bool → MatrixFamily (g + r) R) : block3 s t (ofBoolBlocks Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [block3, ofBoolBlocks, chartData4]
theorem ext_of_blocks {Y Z : MatrixFamily ((g + g) + (r + r)) R} (h : ∀ s t, block3 s t Y = block3 s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (EuclideanPlane g r).surjective a
  obtain ⟨b, rfl⟩ := (EuclideanPlane g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def pairedConstruction (A : Bool → MatrixFamily (g + r) R) : MatrixFamily ((g + g) + (r + r)) R := left_auxiliary_condition_proof (A false) (A true)
theorem block_diag (s t : Bool) (A : Bool → MatrixFamily (g + r) R) : block3 s t (pairedConstruction A) = if s = t then A s else 0 :=
  block_from_blocks s t fun s t => if s = t then A s else 0
theorem block_mul (s t : Bool) (Y Z : MatrixFamily ((g + g) + (r + r)) R) :
    block3 s t (Y * Z) = block3 s false Y * block3 false t Z + block3 s true Y * block3 true t Z := by
  ext a b
  simp only [block3, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (EuclideanPlane g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem block_diag_mul2 (s t : Bool) (A : Bool → MatrixFamily (g + r) R) (Y) : block3 s t (pairedConstruction A * Y) = A s * block3 s t Y := by
  rw [block_mul, block_diag, block_diag]; cases s <;> simp
theorem block_mul_diag (s t : Bool) (A : Bool → MatrixFamily (g + r) R) (Y) : block3 s t (Y * pairedConstruction A) = block3 s t Y * A t := by
  rw [block_mul, block_diag, block_diag]; cases t <;> simp
def blockLinear (s t : Bool) : MatrixFamily ((g + g) + (r + r)) R →ₗ[R] MatrixFamily (g + r) R := ⟨⟨block3 s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem block_sub (s t : Bool) (Y Z : MatrixFamily ((g + g) + (r + r)) R) : block3 s t (Y - Z) = block3 s t Y - block3 s t Z := rfl
theorem block_add (s t : Bool) (Y Z : MatrixFamily ((g + g) + (r + r)) R) : block3 s t (Y + Z) = block3 s t Y + block3 s t Z := rfl
theorem block_smul (s t : Bool) (c : R) (Y : MatrixFamily ((g + g) + (r + r)) R) : block3 s t (c • Y) = c • block3 s t Y := rfl
theorem map_paired_matrix {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → MatrixFamily (g + r) R) :
    (pairedConstruction A).map f = pairedConstruction fun j => (A j).map f := ext_of_blocks fun s t => by
  change (block3 s t (pairedConstruction A)).map f = _
  rw [block_diag, block_diag]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem symplectic_form_eq_diag : J (Fin ((g + g) + (r + r))) R = pairedConstruction fun _ => J (Fin (g + r)) R := ext_of_blocks fun s t => by
  rw [block_diag]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [block3, chartData4, EuclideanPlane, J, one_apply]
theorem disc_factor_eq_diag : lowProjection (g + g) (r + r) R = pairedConstruction fun _ => lowProjection g r R := ext_of_blocks fun s t => by
  have h1 : ∀ a, tailIndicator (g + g) (r + r) R (blockIndexEquiv g r g r (.inl a)) = tailIndicator g r R a := fun a => by
    induction a using Fin.addCases <;> simp [blockIndexEquiv, tailIndicator]
  have h2 : ∀ a, tailIndicator (g + g) (r + r) R (blockIndexEquiv g r g r (.inr a)) = tailIndicator g r R a := fun a => by
    induction a using Fin.addCases <;> simp [blockIndexEquiv, tailIndicator]
  rw [block_diag]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [block3, chartData4, EuclideanPlane, lowProjection, diagonal_apply, h1, h2]
theorem analytic_cover_iff_blocks {c : R} {Y : MatrixFamily ((g + g) + (r + r)) R} : IsSymplecticLieWithLowScalar c Y ↔ ∀ s t,
    (block3 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * block3 s t Y = 0 ∧
      block3 s t Y * lowProjection g r R = c • if s = t then lowProjection g r R else 0 := by
  have e1 : ∀ s t, block3 s t (Yᵀ * J _ R + J _ R * Y) = (block3 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * block3 s t Y :=
    fun s t => by rw [symplectic_form_eq_diag, block_add, block_diag_mul2, block_mul_diag]; rfl
  have e2 : ∀ s t, block3 s t (Y * lowProjection _ _ R) = block3 s t Y * lowProjection g r R := fun s t => by rw [disc_factor_eq_diag, block_mul_diag]
  have hBlock : ∀ s t, block3 s t (c • lowProjection (g + g) (r + r) R) = c • if s = t then lowProjection g r R else 0 := fun s t => by
    rw [disc_factor_eq_diag, block_smul, block_diag]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, hBlock]⟩,
    fun h => ⟨ext_of_blocks fun s t => by rw [e1, (h s t).1]; rfl, ext_of_blocks fun s t => by rw [e2, hBlock, (h s t).2]⟩⟩
theorem analytic_cover_diag {c : R} {A : Bool → MatrixFamily (g + r) R} (h : ∀ j, IsSymplecticLieWithLowScalar c (A j)) : IsSymplecticLieWithLowScalar c (pairedConstruction A) := analytic_cover_iff_blocks.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [block_diag, if_true]; exact h s
  · simp [block_diag, e, Ne.symm e]
theorem IsSymplecticLieWithLowScalar.block3 {c : R} {Y : MatrixFamily ((g + g) + (r + r)) R} (h : IsSymplecticLieWithLowScalar c Y) (s : Bool) : IsSymplecticLieWithLowScalar c (block3 s s Y) := by
  have := analytic_cover_iff_blocks.1 h s s
  rwa [if_pos rfl] at this
theorem analytic_cover_neg_one_sub : IsSymplecticLieWithLowScalar (-1 : R) (pp g r R - lowProjection g r R) :=
  ⟨by rw [IsInfinitesimallySymplectic, transpose_sub, highProjection_transpose, lowProjection_transpose, mul_sub, J_mul_highProjection, toR_J2]; noncomm_ring, by rw [sub_mul, high_mul_low_eq_zero, lowProjection_idem]; simp⟩
end
theorem Frame2.product_mem_and_graph_eq (F : Frame2) {T : Bool → CoordinateFamily (g + r)} (h : ∀ j, T j ∈ siegelBlockMatrices g r) :
    reindexedBlockDiagonal (T false) (T true) ∈ siegelBlockMatrices (g + g) (r + r) ∧ inducedMap (reindexedBlockDiagonal (T false) (T true)) = pairedConstruction fun j => inducedMap (T j) :=
  have k := (F.hRegular18 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* SubFamily (g + r)} {π : Bool → G →* SubFamily g} {𝒯 : Set (Bool → CoordinateFamily (g + r))}
theorem exists_conj_combination_of_diff (F : Frame2) (M : PairedMonodromyData ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, IsParabolicInfinitesimal Y → ∀ s t, (inducedMap (T s) - inducedMap (T' s)) * cast2 ℂ (block3 s t Y) - cast2 ℂ (block3 s t Y) * (inducedMap (T t) - inducedMap (T' t)) =
      ∑ i, c i • (repMatrix ℂ (ρ s (γ i)) * cast2 ℂ (block3 s t Y) * repMatrix ℂ (ρ t (γ i))⁻¹ - cast2 ℂ (block3 s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (blockLinear s t) (k Y hY)
  rw [map_sum, (F.product_mem_and_graph_eq (M.mem T h)).2, (F.product_mem_and_graph_eq (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = block3 s t _
    simp only [sub_mul, mul_sub, block_sub, block_diag_mul2, block_mul_diag]; rfl
  · change c i • cast2 ℂ (block3 s t ((pairedConstruction fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (pairedConstruction fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [map_paired_matrix _ Int.cast_zero, map_paired_matrix _ Int.cast_zero, block_sub, block_mul_diag, block_diag_mul2, cast_sub2, cast_mul5, cast_mul5,
      ← cast_intMatrix2 (K := ℂ), ← cast_intMatrix2 (K := ℂ)]
    rfl

theorem conjugate_beta_compatible (F : Frame2) (M : PairedMonodromyData ρ π 𝒯) {𝔲 : Sub r} (u : depth4 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, MixedShimura2.TorsionMatrixCompatibility (conjLinear (ρ true) (beta2 𝔲 (s true))) (T true) := fun T hT => by
  have le : conjLinear (ρ true) (beta2 𝔲 (s true)) ≤ beta2 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, conjAct_one] at this
  have st : ∀ γ, ∀ A ∈ conjLinear (ρ true) (beta2 𝔲 (s true)), conjAction3 ℚ (ρ true γ) A ∈ conjLinear (ρ true) (beta2 𝔲 (s true)) :=
    fun γ A h δ => by rw [← conjAct_mul, ← map_mul]; exact h _
  have k1_2 : ∀ T ∈ 𝒯, ∀ A ∈ conjLinear (ρ true) (beta2 𝔲 (s true)), (inducedMap (T true) - inducedMap (s true)) * cast2 ℂ A -
      cast2 ℂ A * (inducedMap (T true) - inducedMap (s true)) ∈ MixedShimura2.degreeBlock (conjLinear (ρ true) (beta2 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := exists_conj_combination_of_diff F M hT hs
    obtain ⟨d, hd⟩ := block_condition_iff_decomposition.1 (mem_beta_iff.1 (le hA)).2
    have := k (pairedConstruction fun _ => A) (block_condition_iff_decomposition.2 ⟨d, analytic_cover_diag fun _ => hd⟩) true true
    rw [block_diag, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (rat_cast_mem_complexification hA))
    have := rat_cast_mem_complexification (st (γ i) A hA)
    rwa [cast_conj] at this
  refine ⟨M.mem T hT _, fun A hA => (mem_beta_iff.1 (le hA)).2, fun A hA => ?_⟩
  have k2 : inducedMap (s true) * cast2 ℂ A - cast2 ℂ A * inducedMap (s true) ∈ MixedShimura2.degreeBlock (conjLinear (ρ true) (beta2 𝔲 (s true))) :=
    mem_complexification_iff_forall_linear_map.2 fun l γ => by
      rw [← map_conj_linear]
      refine mem_complexification_iff_forall_linear_map.1 ?_ l
      rw [conj_commutator, ← cast_conj, ← (F.action_mem_and_complexStructure (M.mem s hs _) (M.rho_spec true γ).1).2]
      convert add_mem (complexification_mono le (k1_2 _ (M.diagonal_equalizer_stable γ s hs) _ (st γ A hA)))
        ((F.compatible_of_admissible2 (F.normalizer_hull_admissible (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * cast2 ℂ _ - cast2 ℂ _ * _)
      noncomm_ring
  convert add_mem (k1_2 T hT A hA) k2 using 1
  change _ * cast2 ℂ _ - cast2 ℂ _ * _ = _
  noncomm_ring
end
theorem exists_conjugate_beta_of_frame (F : Frame2) : UnipotentGeneratedTorusAction := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨conjLinear (ρ true) (beta2 𝔲 (s true)), fun _ => Iff.rfl,
  conjugate_beta_compatible F M u hs, fun _ hT => F.weaklySpecial_subset_hull (M.mem s hs _) u ⟨hT.1, complexification_mono (fun A h => by
    have := h 1
    rwa [map_one, conjAct_one] at this) hT.2⟩, fun _ => F.mem_of_mem_normalizer (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (matrix_condition_of_fixes_low_vectors : p * q = 0) (qp : q * p = 0)
theorem mul_assoc_of_mul_eq {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq matrix_condition_of_fixes_low_vectors qp
theorem commutator_diff_eq_conj_sum {u D₁ D₂ : A} {c : ℂ} (huq : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (hD1Comm : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (hD2Comm : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, matrix_condition_of_fixes_low_vectors, qp, huq, pu, mul_assoc_of_mul_eq pp, mul_assoc_of_mul_eq qq,
      mul_assoc_of_mul_eq matrix_condition_of_fixes_low_vectors, mul_assoc_of_mul_eq qp, mul_assoc_of_mul_eq huq, mul_assoc_of_mul_eq pu, d₁.1, d₁.2, d₂.1, d₂.2, mul_assoc_of_mul_eq d₁.1, mul_assoc_of_mul_eq d₁.2, mul_assoc_of_mul_eq d₂.1, mul_assoc_of_mul_eq d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, hD1Comm, hD2Comm, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, hIterTwoPow⟩, ⟨hIterAckFive, hIterAckSix⟩, a7, hAckEight⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, matrix_condition_of_fixes_low_vectors, qp, huq, pu, mul_assoc_of_mul_eq pp, mul_assoc_of_mul_eq qq,
    mul_assoc_of_mul_eq matrix_condition_of_fixes_low_vectors, mul_assoc_of_mul_eq qp, mul_assoc_of_mul_eq huq, mul_assoc_of_mul_eq pu, a1, a2, a3, hIterTwoPow, hIterAckFive, hIterAckSix, a7, hAckEight, mul_assoc_of_mul_eq a1, mul_assoc_of_mul_eq a2, mul_assoc_of_mul_eq a3, mul_assoc_of_mul_eq hIterTwoPow, mul_assoc_of_mul_eq hIterAckFive, mul_assoc_of_mul_eq hIterAckSix,
    mul_assoc_of_mul_eq a7, mul_assoc_of_mul_eq hAckEight, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem two_smul_eq_double_bracket {y w : A} (hTypeAux : y * q = 0) (hpy2 : p * y = 0) (hy : y = y * p + q * y - q * y * p) (hwq2 : w * q = -q)
    (scale2 : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, matrix_condition_of_fixes_low_vectors, qp, hTypeAux, hpy2, hwq2, scale2, mul_assoc_of_mul_eq pp, mul_assoc_of_mul_eq qq,
    mul_assoc_of_mul_eq matrix_condition_of_fixes_low_vectors, mul_assoc_of_mul_eq qp, mul_assoc_of_mul_eq hTypeAux, mul_assoc_of_mul_eq hpy2, mul_assoc_of_mul_eq hwq2, mul_assoc_of_mul_eq scale2, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def projectionLinearMap (R : Type) [CommRing R] : MatrixFamily (g + r) R →ₗ[R] MatrixFamily g R := ⟨⟨castBlock, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem mul_eq_projection_mul {γ δ : SubFamily (g + r)} {γ₀ δ₀ : SubFamily g} (h : FixesLowVectors γ) (k : FixesLowVectors δ) (e : γ₀.1 = castBlock γ.1) (f : δ₀.1 = castBlock δ.1) :
    (γ₀ * δ₀).1 = castBlock (γ * δ).1 := by
  have z : repMatrix ℤ δ = δ.1 := by ext; simp [repMatrix]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    projection_mul_of_intertwines (X := 1) (Y := 1) (by rw [fixesLow_iff.1 h, mul_one]) (by rw [← z, highProjection_mul_cast k, one_mul])]
theorem mem_complexification_of_zero_projection {𝔥 : Lie (g + r)} {w : MatrixFamily (g + r) ℚ} (hw : w ∈ 𝔥) (hWidthBound : IsSymplecticLieWithLowScalar (-1) w) (hMNonneg24 : castBlock w = 0) {y : MatrixFamily (g + r) ℂ}
    (hSpan31 : IsSymplecticLieWithLowScalar 0 y) (y2 : castBlock y = 0) (k : y * cast2 ℂ w - cast2 ℂ w * y ∈ MixedShimura2.degreeBlock 𝔥) : y ∈ MixedShimura2.degreeBlock 𝔥 := by
  have hActivity2 := hWidthBound.cast2 (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [two_smul_eq_double_bracket (pp_mul_self g r ℂ) (lowProjection_idem g r ℂ) (high_mul_low_eq_zero g r ℂ) (low_mul_high_eq_zero g r ℂ) (by simpa using hSpan31.2) (by simpa using hSpan31.p) (eq_block_decomp_of_restrict_zero hSpan31 y2)
    (by simpa using hActivity2.2) (by simpa using hActivity2.p) (eq_block_decomp_of_restrict_zero hActivity2 (by change cast2 ℂ (castBlock w) = 0; rw [hMNonneg24, cast_zero7]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (commutator_mem_complexification2 (fun _ a _ b => commutator_mem a b) _ k _ (rat_cast_mem_complexification hw))

theorem biquadratic_eval_difference_bounds (F : Frame2) : GraphDifferenceInComplexification := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs hSpec T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.rho_spec j γ).1
  have key : ∀ T' ∈ 𝒯, inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false)) ∈ MixedShimura2.degreeBlock (beta2 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, IsSymplecticLieWithLowScalar 0 (inducedMap (T j) - inducedMap (T' j)) := fun j => by
      simpa using (F.complexStructure_lowEigen (M.mem T hT j)).sub2 (F.complexStructure_lowEigen (M.mem T' hT' j))
    have x1 : IsSymplecticLieWithLowScalar 0 (inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false))) := by simpa using (d true).sub2 (d false)
    have hDiffEq : castBlock (inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false))) =
        local_rules (hcLe2 (tau2 (T true)) - hcLe2 (tau2 (T' true)) - (hcLe2 (tau2 (T false)) - hcLe2 (tau2 (T' false)))) := by
      simp only [restrict_sub, real_cast_sub, F.restrict_complexStructure (M.mem T hT _), F.restrict_complexStructure (M.mem T' hT' _)]
    have s1 : ∀ y ∈ beta2 𝔲 (s true), castBlock y = 0 → (inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false))) * cast2 ℂ y -
        cast2 ℂ y * (inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false))) ∈ MixedShimura2.degreeBlock (beta2 𝔲 (s true)) := by
      intro y hy hyProp
      obtain ⟨c, hc⟩ := block_condition_iff_decomposition.1 (mem_beta_iff.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := exists_conj_combination_of_diff F M hT hT'
      have k1_2 := k (pairedConstruction fun _ => pp g r ℚ - lowProjection g r ℚ) (block_condition_iff_decomposition.2 ⟨_, analytic_cover_diag fun _ => analytic_cover_neg_one_sub⟩)
      have k2 := k (ofBoolBlocks fun s t => cond s (cond t 0 (1 - pp g r ℚ - lowProjection g r ℚ)) (cond t (pp g r ℚ + lowProjection g r ℚ - 1) 0))
        (block_condition_iff_decomposition.2 ⟨0, analytic_cover_iff_blocks.2 fun s t => by
          cases s <;> cases t <;>
            simp [block_from_blocks, highProjection_transpose, lowProjection_transpose, sub_mul, add_mul, mul_sub, mul_add, J_mul_highProjection, toR_J2, high_mul_low_eq_zero, lowProjection_idem] <;> abel⟩)
      have hD1Comm := k1_2 false false
      have hD2Comm := k1_2 true true
      have h21 := k2 true false
      have h12 := k2 false true
      simp only [block_diag, block_from_blocks, if_true, cond_true, cond_false, cast_sub2, cast_add6, cast_one6, cast_highProjection, cast_lowProjection] at hD1Comm hD2Comm h21 h12
      have c' := hc.cast2 (K := ℂ)
      rw [commutator_diff_eq_conj_sum (pp_mul_self g r ℂ) (lowProjection_idem g r ℂ) (high_mul_low_eq_zero g r ℂ) (low_mul_high_eq_zero g r ℂ) c'.2 c'.p
        (eq_block_decomp_of_restrict_zero c' (by change cast2 ℂ (castBlock y) = 0; rw [hyProp, cast_zero7])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨cast_mul_lowProjection (hP _ _), highProjection_mul_cast (hP _ _)⟩,
          ⟨cast_mul_lowProjection (fixes_low_inv (hP _ _)), highProjection_mul_cast (fixes_low_inv (hP _ _))⟩, ⟨cast_mul_lowProjection (hP _ _), highProjection_mul_cast (hP _ _)⟩,
          cast_mul_lowProjection (fixes_low_inv (hP _ _)), highProjection_mul_cast (fixes_low_inv (hP _ _))⟩) hD1Comm hD2Comm h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (rat_cast_mem_complexification hy))
      have := (conj_complex_span_iff (hSpec (γ i)) _).1 (rat_cast_mem_complexification hy)
      rwa [conjAction3, _root_.mul_inv_rev, inv_inv, castMatrix_mul7, castMatrix_mul7] at this
    have hKey := M.pure.key false true (twoSidedOrbit (π true) (π false) Set.univ 1)
      (fun γ => conj_mem_twoSidedOrbit (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
    rw [castReal_one, pairAd_apply, mul_one, one_mul, ← adMatrix_sub] at hKey
    obtain ⟨w, hwMem, hWidthBound, hMNonneg24⟩ := F.exists_neg_one_low_scalar_in_partner ms'
    have hw : w ∈ beta2 𝔲 (s true) := F.lie_le_beta ms' u ((le_sup_left : MixedShimura2.partner _ ≤ specialHull 𝔲 _) hwMem)
    generalize inducedMap (T true) - inducedMap (T' true) - (inducedMap (T false) - inducedMap (T' false)) = x at *
    generalize hcLe2 (tau2 (T true)) - hcLe2 (tau2 (T' true)) - (hcLe2 (tau2 (T false)) - hcLe2 (tau2 (T' false))) = x₀ at *
    have hCommMemBlock : ∀ A ∈ beta2 𝔲 (s true), x * cast2 ℂ A - cast2 ℂ A * x ∈ MixedShimura2.degreeBlock (beta2 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := block_condition_iff_decomposition.1 (mem_beta_iff.1 hA).2
      have c' := hc.cast2 (K := ℂ)
      have s2 : map_mem2 (adTensor x₀) (cast2 ℝ (castBlock A)) ∈ baseChangeSubmodule ℝ ((beta2 𝔲 (s true)).toSubmodule.map (projectionLinearMap ℚ)) :=
        realSpan_map_mem_of_generators ⟨⟨fun y => map_mem2 y (cast2 ℝ (castBlock A)), fun _ _ => add_left3 _ _ _⟩, fun _ _ => smul_left3 _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change map_mem2 (Matrix.map (adjointKron _ * 1 * adjointKron _) _) _ ∈ _
          rw [mul_one, ← kroneckerConj_mul, act_kroneckerConj_eq_conjAct, ← cast_conj, ← restrict_conj hc (fixes_low_vectors_mul (hP true γ) (fixes_low_inv (hP false γ)))
            (mul_eq_projection_mul (hP _ _) (fixes_low_inv (hP _ _)) (M.rho_spec _ _).2 (by simpa only [map_inv] using (M.rho_spec false γ⁻¹).2))]
          exact rat_cast_mem_base_change ⟨_, (mem_iff_conj_mem_of_transport (hSpec γ) A).1 hA, rfl⟩) _ hKey
      rw [apply_adTensor, ← real_cast_mem_complex_span_iff, real_cast_sub, real_cast_mul, real_cast_mul, complexify_cast, ← hDiffEq] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (MixedShimura2.degreeBlock (beta2 𝔲 (s true))).map (projectionLinearMap ℂ) :=
        span_induction_cast LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, rat_cast_mem_complexification hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := exists_lowEigen_of_complex_span (fun _ h => (mem_beta_iff.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (rat_cast_mem_complexification hw))
      have hActivity2 := hWidthBound.cast2 (K := ℂ)
      have := mem_complexification_of_zero_projection hw hWidthBound hMNonneg24 (y := x * cast2 ℂ A - cast2 ℂ A * x - (A' + e • cast2 ℂ w))
        (by simpa using (x1.monoElt c').sub2 (he.add (hActivity2.smul e)))
        (by rw [restrict_sub, restrict_sub, restrict_add, restrict_smul2, restrict_mul_of_lowEigen x1 c', restrict_mul_of_lowEigen c' x1, show castBlock A' = _ from a2,
              show castBlock (cast2 ℂ w) = cast2 ℂ (castBlock w) from rfl, hMNonneg24, cast_zero7, smul_zero, add_zero]; exact sub_self _)
        (by
          have hStepApplied := s1 _ (commutator_mem hA hw) (by rw [restrict_sub, restrict_mul_of_lowEigen hc hWidthBound, restrict_mul_of_lowEigen hWidthBound hc, hMNonneg24]; simp)
          have hCombined := commutator_mem_complexification2 (fun _ a _ b => commutator_mem a b) _ (s1 w hw hMNonneg24) _ (rat_cast_mem_complexification hA)
          have hCombinedW := commutator_mem_complexification2 (fun _ a _ b => commutator_mem a b) _ a3 _ (rat_cast_mem_complexification hw)
          rw [cast_sub2, cast_mul5, cast_mul5] at hStepApplied
          convert sub_mem (add_mem hStepApplied hCombined) hCombinedW using 1
          generalize A' + e • cast2 ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact mem_complexification_iff_forall_linear_map.2 fun l => F.mem_of_mem_normalizer ms' u (block_condition_iff_decomposition.2 ⟨_, x1.zero_add_shift_eq_mixed_add_zero l⟩) (mem_normalizer_iff3.2 fun A hA => by
      have := mem_complexification_iff_forall_linear_map.1 (hCommMemBlock A hA) l
      rwa [map_sub_linear, map_rat_cast_matrix_mul, map_mul_rat_cast2] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → CoordinateFamily (g + r) => inducedMap (τ j)) {τ | ∀ j, τ j ∈ siegelBlockMatrices g r} := fun j =>
    F.continuousOn_complexStructure2.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(MixedShimura2.degreeBlock _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end MixedShimura2.Special2.G
