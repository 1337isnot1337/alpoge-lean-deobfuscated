/- Reading edition
Shows conjugation by rational matrices preserves spans and complexified Lie algebras,
intertwines period graphs, preserves special hulls, and combines these to prove the
conjugation transport statement.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SiegelCoordinateChart.T
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem toC_mul5 (A B : MatrixFamily G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem toC_one : toC (1 : MatrixFamily G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rat_matrix_mul (A B : MatrixFamily G ℤ) : intToRat (A * B) = intToRat A * intToRat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intCast_one : intToRat (1 : MatrixFamily G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem arithmeticAction_one_apply (T : CoordinateFamily G) : rationalSymplecticAction 1 T = T := by
  rw [rationalSymplecticAction, show (1 : MatrixFamily G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from toC_one.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem eq_of_comp_equiv_symm_eq {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem conj_mul_conj2 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem conj_mem_of_mem_span {K : Type} [Field K] {s : Set (MatrixFamily G K)} {U : Submodule K (MatrixFamily G K)} (a b : MatrixFamily G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : MatrixFamily G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem conj_mem_baseChange {𝔩 liePrime : Lie G} {a b : MatrixFamily G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ liePrime) {X : MatrixFamily G ℂ} (hX : X ∈ degreeBlock 𝔩) :
    toC a * X * toC b ∈ degreeBlock liePrime := conj_mem_of_mem_span _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [toC_mul5, toC_mul5]⟩) hX

theorem inv_symplectic_and_mul_inv {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) : IsLowFixingSymplectic α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem conj_mem_of_mem {α A : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (hA : IsParabolicInfinitesimal A) : IsParabolicInfinitesimal (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := inv_symplectic_and_mul_inv h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have hAlphaTransJ : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have hConj := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at hConj
  rw [IsInfinitesimallySymplectic, transpose_mul, transpose_mul, mul_assoc, mul_assoc, hAlphaTransJ, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← hConj]
  simp only [mul_assoc]

theorem inv_mul_cancel_left_of_det_ne_zero {A : MatrixFamily G ℂ} (h : A.det ≠ 0) (B : Matrix (SymplecticIndex G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem exists_period_factor_of_intertwine {T T' : CoordinateFamily (g + r)} (h : (left_supplement_of_base T).det ≠ 0) (h' : (left_supplement_of_base T').det ≠ 0) {a : MatrixFamily (g + r) ℂ}
    (H : inducedMap T' * a = a * inducedMap T) : ∃ Y : CoordinateFamily (g + r), a * periodGraphInclusion T = periodGraphInclusion T' * Y := by
  have h1 : ∀ T : CoordinateFamily (g + r), periodGraphInclusion T = left_supplement_of_base T * fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)) := fun T => by
    rw [left_supplement_of_base, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T := by
    rw [inducedMap, h1, Matrix.mul_assoc, (inv_mul_cancel_left_of_det_ne_zero h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ, a * periodGraphInclusion T = left_supplement_of_base T' * Y := ⟨_, (inv_mul_cancel_left_of_det_ne_zero h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * periodGraphInclusion T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, inducedMap, Matrix.mul_assoc, (inv_mul_cancel_left_of_det_ne_zero h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (inv_mul_cancel_left_of_det_ne_zero h' (I • Y)).1, ← this, (inv_mul_cancel_left_of_det_ne_zero h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem periodSpace_finrank_le {T T' : CoordinateFamily (g + r)} (h : (left_supplement_of_base T).det ≠ 0) (h' : (left_supplement_of_base T').det ≠ 0) {a b : MatrixFamily (g + r) ℚ} (hMulEq19 : a * b = 1)
    (H : inducedMap T' * toC a = toC a * inducedMap T) (H' : inducedMap T * toC b = toC b * inducedMap T') {𝔩 liePrime : Lie (g + r)}
    (hl : ∀ A ∈ liePrime, b * A * a ∈ 𝔩) : hFinMod liePrime T' ≤ hFinMod 𝔩 T := by
  obtain ⟨Y, hY⟩ := exists_period_factor_of_intertwine h h' H
  obtain ⟨Y', hY'⟩ := exists_period_factor_of_intertwine h' h H'
  obtain ⟨k, hk⟩ : ∃ k : CoordinateFamily (g + r), periodGraphQuotient T' * toC a = k * periodGraphQuotient T := by
    have h1 : periodGraphQuotient T' * toC a * periodGraphInclusion T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]; simp
    generalize periodGraphQuotient T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [periodGraphQuotient, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (periodGraphQuotient T * toC (b * A * a) * periodGraphInclusion T) * Y' = periodGraphQuotient T' * toC A * periodGraphInclusion T'
  conv_rhs => rw [← eq_of_comp_equiv_symm_eq hMulEq19 A, toC_mul5, toC_mul5, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem conj_preserves_specialHull (h5 : MumfordTateAlgebraStatement) {T T' : CoordinateFamily (g + r)} (hT : T' ∈ siegelBlockMatrices g r) {a b : MatrixFamily (g + r) ℚ} (hMulEq19 : a * b = 1)
    (hMulEqRev : b * a = 1) (H : inducedMap T = toC b * inducedMap T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ modular_uniform_below_budget g 𝔲, a * A * b = A) :
    ∀ A ∈ specialHull 𝔲 T, a * A * b ∈ specialHull 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (specialHull 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ specialHull 𝔲 T') (hB : a * B * b ∈ specialHull 𝔲 T') => by
        have := (specialHull 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, conj_mul_conj2 hMulEqRev, conj_mul_conj2 hMulEqRev, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : specialHull 𝔲 T ≤ 𝔨)
  · show inducedMap T ∈ degreeBlock 𝔨
    rw [H]
    refine conj_mem_baseChange (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ specialHull 𝔲 T'
    rw [eq_of_comp_equiv_symm_eq hMulEq19]
    exact (le_sup_left : partner T' ≤ _) hA
  · show a * A * b ∈ specialHull 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : modular_uniform_below_budget g 𝔲 ≤ _) hA

theorem conjugation_transport_of_inputs (h1 : LieBlockAlgebraStatement) (h2 : JacobiGroupLiftStatement) (h4 : ComplexStructureEquivariance) (h5 : MumfordTateAlgebraStatement) : ConjugationTransportStatement := by
  intro g r α hα
  obtain ⟨hβ, hMulEq19, hMulEqRev⟩ := inv_symplectic_and_mul_inv hα
  have ad_mul_zero : toC α * toC α⁻¹ = 1 := by rw [← toC_mul5, hMulEq19, toC_one]
  have hInvMulSelf : toC α⁻¹ * toC α = 1 := by rw [← toC_mul5, hMulEqRev, toC_one]
  have hg : ∀ T ∈ siegelBlockMatrices g r, rationalSymplecticAction α T ∈ siegelBlockMatrices g r ∧ inducedMap (rationalSymplecticAction α T) = toC α * inducedMap T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv ad_mul_zero]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have hGammaSpec := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at hGammaSpec
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ modular_uniform_below_budget g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [hGammaSpec 0 0 0 S (by simp [IsInfinitesimallySymplectic]), mul_assoc, hMulEq19, mul_one]
    simp [scaledBoxBudget]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ modular_uniform_below_budget g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, eq_of_comp_equiv_symm_eq hMulEqRev]
  have hp : ∀ A, IsParabolicInfinitesimal A → castBlock (α * A * α⁻¹) = γ * castBlock A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [hGammaSpec _ a v S a3, mul_assoc, hMulEq19, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have hConjIff : ∀ 𝔩 liePrime : Lie (g + r), HasBoundedDuplicationModel α 𝔩 liePrime ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ liePrime) ∧ ∀ A ∈ liePrime, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 liePrime => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((eq_of_comp_equiv_symm_eq hMulEq19 A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => eq_of_comp_equiv_symm_eq hMulEqRev A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (hConjIff _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (hConjIff _ _).2 ⟨conj_preserves_specialHull h5 (hg T hT).1 hMulEq19 hMulEqRev (by rw [(hg T hT).2, eq_of_comp_equiv_symm_eq hInvMulSelf]) (hu 𝔲),
      conj_preserves_specialHull h5 hT hMulEqRev hMulEq19 (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 liePrime hc => ?_⟩
  obtain ⟨c1, c2⟩ := (hConjIff _ _).1 hc
  have par : (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → ∀ A ∈ liePrime, IsParabolicInfinitesimal A := fun h A hA => eq_of_comp_equiv_symm_eq hMulEq19 A ▸ conj_mem_of_mem hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ conj_mem_baseChange c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : FixesLowVectors δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, intToRat, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have hMapInv : intToRat δ⁻¹.1 = (intToRat δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← rat_matrix_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, intCast_one])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← eq_of_comp_equiv_symm_eq hMulEq19 A]
    refine conj_mem_of_mem_span _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, rat_matrix_mul, rat_matrix_mul, hMapInv, a3, ← mul_assoc,
      mul_assoc (intToRat δ'.1) _ (_ * _), mul_assoc (intToRat δ'.1) (_ * _), eq_of_comp_equiv_symm_eq hMulEqRev]
  · rw [hp A (hP A hA.1)]
    refine conj_mem_of_mem_span _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [conj_mul_conj2 hMulEqRev, conj_mul_conj2 hMulEqRev, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := conj_mem_baseChange c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← conj_mul_conj2 hInvMulSelf, ← conj_mul_conj2 hInvMulSelf, ← (hg T hT).2, ← toC_mul5, ← toC_mul5, eq_of_comp_equiv_symm_eq hMulEq19] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact conj_mem_baseChange c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, hMulEq19, arithmeticAction_one_apply]⟩
    have := conj_mem_baseChange c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, eq_of_comp_equiv_symm_eq hInvMulSelf, ← inv_eq_right_inv hInvMulSelf, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : inducedMap (rationalSymplecticAction α T) * toC α = toC α * inducedMap T := by rw [(hg T hT).2, mul_assoc, hInvMulSelf, mul_one]
    have hGraphConj : inducedMap T * toC α⁻¹ = toC α⁻¹ * inducedMap (rationalSymplecticAction α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, hInvMulSelf, one_mul]
    exact le_antisymm (periodSpace_finrank_le a1 a2 hMulEq19 a3 hGraphConj c2) (periodSpace_finrank_le a2 a1 hMulEqRev hGraphConj a3 c1)

end MixedShimura2.SiegelCoordinateChart.T
