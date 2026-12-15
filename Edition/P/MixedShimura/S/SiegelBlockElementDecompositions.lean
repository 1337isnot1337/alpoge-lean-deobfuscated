/- Reading edition
Decomposes symmetric real matrices and imaginary parts of reduced period matrices into
block Lie elements, bounds entries of embedded elements, and assembles these into a block
Lie statement.
-/

import P.MixedShimura.P.PeriodIndicesAndLieValueContext

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.scaleFactor5
open Matrix Complex Siegel2 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem toSubmodule_add {R : Type} [Field R] (c c' : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : MixedShimura2.ReducedFourVertexData r R) :
    toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') :=
  (map_add (blockElementLinear g r R) (c, a, v, S) (c', a', v', S')).symm

theorem blockElement_congr {R : Type} [Field R] {c : R} {a a' : MatrixFamily g R} {v v' : IsPowerProductForm g r R} {S S' : MixedShimura2.ReducedFourVertexData r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : toSubmodule2 c a v S = toSubmodule2 c a' v' S' := by rw [h1, h2, h3]

theorem symm_decomposes_blockElement (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : empty2 A =
    toSubmodule2 0 (empty2 (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine ext_via_reindex fun x y => ?_
  rw [blockElement_reindex_apply, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [empty2, e3, h.apply]

theorem alt_fromRows_zero (v : IsPowerProductForm g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    scaledBoxBudget v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [scaledBoxBudget, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def indexEmbed (X Z : Matrix (Fin g) (Fin g) ℝ) : MatrixFamily g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def symplecticCorrection (j : MatrixFamily g ℝ) (v : IsPowerProductForm g r ℝ) : MatrixFamily (g + r) ℝ := toSubmodule2 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • scaledBoxBudget v (j * v)))

theorem indexEmbed_entries_bounded (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : IsPowerProductForm g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |symplecticCorrection (indexEmbed X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × IsPowerProductForm g r ℝ => indexEmbed p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × IsPowerProductForm g r ℝ =>
      symplecticCorrection (indexEmbed p.1 p.2.1) p.2.2 := by
    refine (blockElementLinear g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × IsPowerProductForm g r ℝ => ((0 : ℝ), indexEmbed p.1 p.2.1, -(indexEmbed p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • scaledBoxBudget p.2.2 (indexEmbed p.1 p.2.1 * p.2.2)))) ?_
    unfold scaledBoxBudget
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : SymplecticIndex (g + r) × SymplecticIndex (g + r), |symplecticCorrection (indexEmbed p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : SymplecticIndex (g + r) × SymplecticIndex (g + r) =>
    |symplecticCorrection (indexEmbed X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem imag_part_block_identity {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    toSubmodule2 0 (hcLe2 (tau2 T)) (-(hcLe2 (tau2 T) * lowerUnit T)) (-(hSignSq T).map im - (2 : ℝ)⁻¹ • scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T)) +
      empty2 (T.map im) = symplecticCorrection (indexEmbed ((tau2 T).map re) ((tau2 T).map im)⁻¹) (lowerUnit T) := by
  have e1 : indexEmbed ((tau2 T).map re) ((tau2 T).map im)⁻¹ = hcLe2 (tau2 T) + empty2 ((tau2 T).map im) := by
    simp [indexEmbed, hcLe2, empty2, fromBlocks_add]
  have e2 : empty2 ((tau2 T).map im) * lowerUnit T = -fromRows ((traceOrthogonalCenter T).map im) 0 := by
    rw [empty2, lowerUnit, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((tau2 T).map im).PosDef from h.2.2).isUnit)]
  rw [symm_decomposes_blockElement _ (h.1.map _), e1, symplecticCorrection, Matrix.add_mul, e2, toSubmodule_add, add_zero]
  refine blockElement_congr rfl ?_ ?_
  · show _ + fromRows ((traceOrthogonalCenter T).map im) 0 = -(_ + -_)
    abel
  · have e3 : scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T + -fromRows ((traceOrthogonalCenter T).map im) 0) =
        scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T) - scaledBoxBudget (lowerUnit T) (fromRows ((traceOrthogonalCenter T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (altBilinear g r ℝ (lowerUnit T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • scaledBoxBudget _ _)
    rw [e3, alt_fromRows_zero]
    ext i j
    simp [hSignSq, local_rules, Matrix.mul_apply]
    ring

theorem map_alt_real_complex (p q : IsPowerProductForm g r ℝ) : local_rules (scaledBoxBudget p q) = scaledBoxBudget (local_rules p) (local_rules q) := by
  have hMapJ : local_rules (J (Fin g) ℝ) = J (Fin g) ℂ := J_map2 ofRealHom
  have hs : ∀ A B : MixedShimura2.ReducedFourVertexData r ℝ, local_rules (A - B) = local_rules A - local_rules B := fun A B => by ext; simp [local_rules]
  simp only [scaledBoxBudget, hs, local_rules_mul, hMapJ]
  rfl

theorem correction_mem_degreeBlock (l1 : coefficientNorm2) (m1 : LieBlockAlgebraStatement) (hLiftMem9 : ComplexStructureEquivariance) (𝔥 : Lie (g + r)) {T : CoordinateFamily (g + r)} (h : MixedShimura2.IsAdmissibleExtension 𝔥 T) :
    local_rules (toSubmodule2 0 (hcLe2 (tau2 T)) (-(hcLe2 (tau2 T) * lowerUnit T))
      (-(hSignSq T).map im - (2 : ℝ)⁻¹ • scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T))) ∈ MixedShimura2.degreeBlock 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : local_rules (hcLe2 (tau2 T)) ∈ symplecticLieSubmodule g := map_preserves ofRealHom ((l1 g).1 (tau2 T) a1.2).2.1
  rw [(hLiftMem9 g r T a1).2.2.1] at a3
  have hPairingMapEq : altBilinear g r ℂ (local_rules (lowerUnit T)) (local_rules (hcLe2 (tau2 T) * lowerUnit T)) = local_rules (scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T)) :=
    (map_alt_real_complex _ _).symm
  have hLowerUnitProduct := local_rules_mul (hcLe2 (tau2 T)) (lowerUnit T)
  generalize hcLe2 (tau2 T) * lowerUnit T = w at *
  generalize scaledBoxBudget (lowerUnit T) w = β at *
  have hTupleMem : blockElementLinear g r ℂ (I, local_rules (hcLe2 (tau2 T)), I • local_rules (lowerUnit T) - local_rules w, (2 * I) • hSignSq T - (2 : ℂ)⁻¹ • local_rules β) ∈ MixedShimura2.degreeBlock 𝔥 := a3
  have hcj : ∀ c a b S, conjMatrix (blockElementLinear g r ℂ (c, a, b, S)) = blockElementLinear g r ℂ (starRingEnd ℂ c, conjMatrix a, conjMatrix b, conjMatrix S) :=
    (toValueContext2 m1 𝔥 hp).conj
  have hAdTupleEq : ∀ c a b S c' a' b' S', a ∈ symplecticLieSubmodule g → a' ∈ symplecticLieSubmodule g → ad (blockElementLinear g r ℂ (c, a, b, S)) (blockElementLinear g r ℂ (c', a', b', S')) =
      blockElementLinear g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', altBilinear g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (toValueContext2 m1 𝔥 hp).monoElt
  have hElementMem : conjMatrix _ ∈ MixedShimura2.degreeBlock 𝔥 := span_le_conj_span 𝔥 hTupleMem
  rw [hcj] at hElementMem
  have R : blockElementLinear g r ℂ (0, local_rules (hcLe2 (tau2 T)), -local_rules w, -(2 : ℂ) • local_rules ((hSignSq T).map im) - (2 : ℂ)⁻¹ • local_rules β) ∈ MixedShimura2.degreeBlock 𝔥 := by
    convert (MixedShimura2.degreeBlock 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem hTupleMem hElementMem) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [local_rules, conjMatrix] <;> ring
  have W : blockElementLinear g r ℂ (1, 0, local_rules (lowerUnit T), hSignSq T + conjMatrix (hSignSq T)) ∈ MixedShimura2.degreeBlock 𝔥 := by
    convert (MixedShimura2.degreeBlock 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem hTupleMem hElementMem) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [local_rules, conjMatrix] <;> ring
  have U := ad_mem_degreeBlock 𝔥 _ W _ R
  rw [hAdTupleEq _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, hPairingMapEq, ← hLowerUnitProduct] at U
  convert add_mem R ((MixedShimura2.degreeBlock 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (toSubmodule_map ofRealHom _ _ _ _).trans ?_
  show blockElementLinear g r ℂ (ofRealHom 0, local_rules (hcLe2 (tau2 T)), local_rules (-w), local_rules (-(hSignSq T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [ad_apply2]) (Prod.ext ?_ ?_)))
  · ext
    simp [local_rules]
  · ext
    simp [local_rules]
    ring

theorem block_lie_assembly (l1 : coefficientNorm2) (exists_singleton_norm_lower_bound : hCoordBounds) (blockLieInput : BlockLieProducts) (m1 : LieBlockAlgebraStatement) (hLiftMem9 : ComplexStructureEquivariance) (hExtInput : WeaklySpecialLatticeStatement) : rankInvariant := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨admissible_iff_index_le l1 exists_singleton_norm_lower_bound blockLieInput m1 hLiftMem9 hExtInput 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (ad_mem_degreeBlock 𝔥) T Δ h
    have b := shift _ (ad_mem_degreeBlock 𝔥) (T + Δ) (-Δ) (by rw [bracket_neg]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(complex_structure_eigen_relations hLiftMem9 h₀.1).2.1, Matrix.smul_mul, quotient_mul_inclusion_eq_zero2, smul_zero]
  · rw [(complex_structure_eigen_relations hLiftMem9 h₀.1).2.1, Matrix.mul_assoc, (complex_structure_eigen_relations hLiftMem9 h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := indexEmbed_entries_bounded g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (MixedShimura2.degreeBlock 𝔥).smul_mem (-I) (correction_mem_degreeBlock l1 m1 hLiftMem9 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, hTauCondition, -, hTauAux, hTauBound⟩ := hT.2.1
  obtain ⟨Z, hZSpec, -, hRatioBound⟩ := Siegel2.Count2.flagWeightsSatisfy.exists_inverse_bounded ((tau2 T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (hTauCondition a) (sq_nonneg _)) hc.le) (hTauAux m)
  have k := hC ((tau2 T).map re) Z (lowerUnit T) (fun a b => le_max_of_le_left ((hTauBound a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (hRatioBound a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv hZSpec, ← imag_part_block_identity h.1] at k
  generalize toSubmodule2 0 (hcLe2 (tau2 T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (reduced_point_bounds hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [local_rules, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [local_rules, empty2, add_comm]

end MixedShimura2.scaleFactor5
