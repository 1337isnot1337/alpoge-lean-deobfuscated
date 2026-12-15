/- Reading edition
Bounds entries of matrix products and positive semidefinite matrices, then constructs a
rational projection onto a rational J-stable subspace that is orthogonal for the
symplectic pairing, yielding height bounds.
-/

import P.AdditionalResults.R.RationalHullOfComplexStructure

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem abs_mul_entry_le7 {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A * B) i j| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ((abs_nonneg _).trans (hA i l)))).trans_eq (by simp))

theorem abs_entry_le_of_posSemidef {A : Matrix ι ι ℝ} (h : A.PosSemidef) {a : ℝ} (ha : ∀ i, A i i ≤ a) (i j : ι) : |A i j| ≤ a := by
  have s : A j i = A i j := h.1.apply i j
  have p := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul] at p q
  rw [abs_le]
  constructor <;> linarith [ha i, ha j]

theorem exists_rational_orthogonal_projection {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {W : Submodule ℝ (ι → ℝ)} (right_base_of_compatible_forms : ArithmeticCompatibleForms E J) (r : IsRat W)
    (st : ∀ x ∈ W, J *ᵥ x ∈ W) : ∃ P : Matrix ι ι ℚ, (∀ x, realMatrix P *ᵥ x ∈ W) ∧ ∀ w ∈ W, ∀ x, logDeriv2 E w (x - realMatrix P *ᵥ x) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (ι → ℚ), ∀ x, x ∈ U ↔ (fun i => (x i : ℝ)) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft ι), fun _ => Iff.rfl⟩
  have o : ∀ v ∈ LinearMap.BilinForm.orthogonal (toBilin' (queryKey E)) U, ∀ w ∈ W, logDeriv2 E w (fun i => (v i : ℝ)) = 0 := by
    refine fun v hv w hw => (Submodule.span_le (p := LinearMap.ker
      ((toBilin' (E.map (Int.cast : ℤ → ℝ))).flip fun i => (v i : ℝ)))).2 ?_ (r hw) |> (toBilin'_apply' _ _ _).symm.trans
    rintro _ ⟨h, a, rfl⟩
    have : toBilin' (queryKey E) _ v = 0 := hv (fun i => a i) ((hU _).2 (by simp only [Rat.cast_intCast]; exact h))
    change toBilin' _ _ _ = 0
    simp only [toBilin'_apply, queryKey, augmentedCoords, map_apply] at this ⊢
    exact_mod_cast this
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (queryKey E)) (W := U) fun x y h => by
      rw [toBilin'_apply'] at h ⊢
      rw [dotProduct_mulVec, ← mulVec_transpose, show (queryKey E)ᵀ = queryKey Eᵀ from rfl, right_base_of_compatible_forms.fiberPerm, intMatrixToRat_neg, neg_mulVec,
        dotProduct_comm, dotProduct_neg, h, neg_zero]).2 (Submodule.disjoint_def.2 fun x hx h => by
      by_contra x0
      exact (right_base_of_compatible_forms.pos _ fun e => x0 (funext fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun e i))).ne'
        (o x h _ (st _ ((hU x).1 hx))))
  choose u hu v hv e using fun j => Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := Pi.single j 1)))
  have m : ∀ (u : ι → ι → ℚ) x, realMatrix (of u)ᵀ *ᵥ x = ∑ j, x j • fun i => (u j i : ℝ) := fun u x => by
    ext i
    simp [realMatrix, mulVec, dotProduct, mul_comm]
  refine ⟨(of u)ᵀ, fun x => m u x ▸ W.sum_mem fun j _ => W.smul_mem _ ((hU _).1 (hu j)), fun w hw x => ?_⟩
  have : (of u)ᵀ + (of v)ᵀ = 1 := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp [one_apply, Pi.single_apply])
  rw [show x - realMatrix (of u)ᵀ *ᵥ x = realMatrix (of v)ᵀ *ᵥ x by
    rw [sub_eq_iff_eq_add', ← add_mulVec, ← show realMatrix _ = realMatrix _ + realMatrix _ from map_add ratMatrixToRealHom _ _, this,
      show realMatrix 1 = 1 from map_one ratMatrixToRealHom, one_mulVec], m, logDeriv2, mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVec_smul, dotProduct_smul, ← logDeriv2, o _ (hv j) w hw, smul_zero]

theorem taggedIndexImage : hKPow := by
  refine fun ι _ _ => ⟨Fintype.card ι ^ 3 + 2, fun E J W X right_base_of_compatible_forms hE hW r st => ?_⟩
  obtain ⟨P, p1, p2⟩ := exists_rational_orthogonal_projection right_base_of_compatible_forms r st
  obtain ⟨f1, f2⟩ := right_base_of_compatible_forms.transpose_mul_antisymm_posDef
  have fix : ∀ x ∈ W, realMatrix P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (right_base_of_compatible_forms.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, logDeriv2 E x y = x ⬝ᵥ realMatrix (queryKey E) *ᵥ y := fun x y => by
    rw [logDeriv2]
    congr 2
  have sk : (realMatrix (queryKey E))ᵀ = -realMatrix (queryKey E) := (congrArg (fun x => realMatrix (queryKey x)) right_base_of_compatible_forms.fiberPerm).trans (map_neg (ratMatrixToRealHom.comp intMatrixToRatHom) E)
  have sq : realMatrix (queryKey E) * realMatrix (queryKey E) = -1 := by
    rw [← ratMatrixToReal_mul, ← intMatrixToRat_mul, hE.1]
    exact (map_neg (ratMatrixToRealHom.comp intMatrixToRatHom) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |realMatrix (queryKey E) i j| ≤ 1 := fun i j => by
    simp only [realMatrix, queryKey, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * realMatrix P = realMatrix P * J ∧ ∀ i j, |realMatrix P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize realMatrix (queryKey E) = e at *
  generalize realMatrix P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have hCommJP : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], hCommJP, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have hTransposeComm : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← hCommJP, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [hTransposeComm, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, hTransposeComm, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := abs_mul_entry_le7 (abs_mul_entry_le7 hW b) (abs_entry_le_of_posSemidef s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (abs_mul_entry_le7 b hW l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, right_base_of_compatible_forms.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have hAbsBound := (abs_nonneg _).trans (hW i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow_of_two_le (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

end ThetaMatrixArithmetic
