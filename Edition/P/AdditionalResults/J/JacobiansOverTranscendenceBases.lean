/- Reading edition
Shows fields over a transcendence basis are separable, constructs dual derivations, proves
a chain rule for Jacobian determinants, and compares Jacobians when coordinates are
extended from a subfield.
-/

import P.AdditionalResults.J.JacobianValuationControl
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformBounds2.AdaptedBasisValuations
open IntermediateField DerivationHeights.Frame2.J Set
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem sector_and_auxiliary_inputs {z : σ → K} (h : IsTranscendenceBasis k z) : Algebra.IsSeparable (adjoin k (range z)) K := by
  have := h.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  infer_instance

open MvPolynomial in
theorem exists_dual_derivations9 [DecidableEq σ] {z : σ → K} (h : IsTranscendenceBasis k z) :
    ∃ D : σ → Derivation k K K, ∀ a b, D a (z b) = if a = b then 1 else 0 := by
  let R := Algebra.adjoin k (range z)
  have := sector_and_auxiliary_inputs h
  have : Algebra.FormallyEtale R (adjoin k (range z)) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (adjoin k (range z)) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale R K := .comp R (adjoin k (range z)) K
  have b := KaehlerDifferential.isBaseChange_of_formallyEtale k R K
  have e : ∀ r : R, aeval z (h.1.aevalEquiv.symm r) = algebraMap R K r := fun r => by
    rw [← h.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let d : σ → Derivation k R K := fun a => .mk' ((aeval z : MvPolynomial σ k →ₐ[k] K).toLinearMap ∘ₗ
    (pderiv a : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∘ₗ h.1.aevalEquiv.symm.toLinearMap) fun r s => by
      show aeval z (pderiv a (h.1.aevalEquiv.symm (r * s))) =
        r • aeval z (pderiv a (h.1.aevalEquiv.symm s)) + s • aeval z (pderiv a (h.1.aevalEquiv.symm r))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, e, e, Algebra.smul_def,
        Algebra.smul_def]
  refine ⟨fun a => (b.lift (d a).liftKaehlerDifferential).compDer (KaehlerDifferential.D k K), fun a c => ?_⟩
  have u : z c = algebraMap R K (h.1.aevalEquiv (X c)) := by rw [h.1.algebraMap_aevalEquiv, aeval_X]
  show b.lift (d a).liftKaehlerDifferential (KaehlerDifferential.D k K (z c)) = _
  rw [u, ← KaehlerDifferential.map_D k k R K, b.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  show aeval z (pderiv a (h.1.aevalEquiv.symm (h.1.aevalEquiv (X c)))) = _
  rw [AlgEquiv.symm_apply_apply, pderiv_X, Pi.single_apply]
  by_cases q : a = c
  · simp [q]
  · simp [q, Ne.symm q]

theorem derivation_ext_of_transcendenceBasis {z : σ → K} (h : IsTranscendenceBasis k z) {δ δ' : Derivation k K K} (e : ∀ b, δ (z b) = δ' (z b)) :
    δ = δ' := by
  have := sector_and_auxiliary_inputs h
  refine Derivation.ext fun a => sub_eq_zero.1 (derivation_eq_zero_of_separable2 (δ - δ') (range z) ?_ a)
  rintro _ ⟨b, rfl⟩
  exact sub_eq_zero.2 (e b)

variable [Fintype σ] [DecidableEq σ]

theorem jacobian_eq_mul_jacobian_dual {z : σ → K} (h : IsTranscendenceBasis k z) {D' : σ → Derivation k K K}
    (du : ∀ a b, D' a (z b) = if a = b then 1 else 0) (D : σ → Derivation k K K) (u : σ → K) :
    map_log_jacobian_det D u = map_log_jacobian_det D z * map_log_jacobian_det D' u := by
  have := sector_and_auxiliary_inputs h
  exact jacobian_comp_eq_mul du (AlgHom.id k K) D u

omit [CharZero k] in
theorem jacobian_dual_eq_one {z : σ → K} {D : σ → Derivation k K K} (du : ∀ a b, D a (z b) = if a = b then 1 else 0) : map_log_jacobian_det D z = 1 := by
  rw [map_log_jacobian_det, ← Matrix.det_one (n := σ)]
  exact congrArg _ (Matrix.ext fun a b => (du a b).trans Matrix.one_apply.symm)

theorem jacobian_ne_zero2 {z z' : σ → K} (h : IsTranscendenceBasis k z) {D : σ → Derivation k K K}
    (du : ∀ a b, D a (z' b) = if a = b then 1 else 0) : map_log_jacobian_det D z ≠ 0 := by
  obtain ⟨D', hDual14⟩ := exists_dual_derivations9 h
  exact left_ne_zero_of_mul_eq_one ((jacobian_eq_mul_jacobian_dual h hDual14 D z').symm.trans (jacobian_dual_eq_one du))

section rel
variable {F L τ : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Fintype τ]
  [DecidableEq τ] {z : σ → L} {D : σ → Derivation k L L} {D' : τ → Derivation F L L} {e : τ ↪ σ}

def sumComplEquiv (e : τ ↪ σ) : τ ⊕ {i // i ∉ range e} ≃ σ :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (@Equiv.sumCompl _ (· ∈ range e) (Classical.decPred _))

def extendByComplement (e : τ ↪ σ) (z : σ → L) (u : τ → L) : σ → L := Sum.elim u (fun b : {i // i ∉ range e} => z b.1) ∘ (sumComplEquiv e).symm

omit [Field L] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem extendCoords_apply (u : τ → L) (x : τ ⊕ {i // i ∉ range e}) : extendByComplement e z u (sumComplEquiv e x) = Sum.elim u (fun b : {i // i ∉ range e} => z b.1) x :=
  congrArg _ ((sumComplEquiv e).symm_apply_apply x)

omit [Fintype σ] [Fintype τ] in
theorem derivation_eq_of_dual_bases (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (hDual14 : ∀ a b, D' a ((z ∘ e) b) = if a = b then 1 else 0) (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (i : τ)
    (a : L) : D (e i) a = D' i a := by
  have : D (e i) = (D' i).restrictScalars k := derivation_ext_of_transcendenceBasis tb fun b => by
    rw [du, Derivation.restrictScalars_apply]
    by_cases hb : b ∈ range e
    · obtain ⟨j, rfl⟩ := hb
      rw [show z (e j) = (z ∘ e) j from rfl, hDual14]
      simp
    · obtain ⟨f, hf⟩ := hF b hb
      rw [← hf, Derivation.map_algebraMap, if_neg fun q => hb ⟨i, q⟩]
  rw [this]
  rfl

omit [CharZero k] [Algebra k F] [IsScalarTower k F L] in
theorem jacobian_extendCoords (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (hDRestrict2 : ∀ i a, D (e i) a = D' i a) (u : τ → L) :
    map_log_jacobian_det D (extendByComplement e z u) = map_log_jacobian_det D' u := by
  classical
  rw [map_log_jacobian_det, ← Matrix.det_submatrix_equiv_self (sumComplEquiv e)]
  have : (Matrix.of fun a b => D a (extendByComplement e z u b)).submatrix (sumComplEquiv e) (sumComplEquiv e) =
      Matrix.fromBlocks (Matrix.of fun a b => D' a (u b)) 0 (Matrix.of fun a b => D a.1 (u b)) 1 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.of_apply, extendCoords_apply]
    rcases x with i | a <;> rcases y with j | b
    · exact hDRestrict2 i _
    · exact (du (e i) b.1).trans (if_neg fun q => b.2 ⟨i, q⟩)
    · rfl
    · refine (du a.1 b.1).trans ?_
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, map_log_jacobian_det]

omit [CharZero k] [DecidableEq σ] [DecidableEq τ] in
theorem complement_isTranscendenceBasis (tb : IsTranscendenceBasis k z) (hTranscComp : IsTranscendenceBasis F (z ∘ e)) (y : {i // i ∉ range e} → F)
    (hy : ∀ b, algebraMap F L (y b) = z b.1) : IsTranscendenceBasis k y := by
  have hAlgIndep : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F L) (by
    rw [show (IsScalarTower.toAlgHom k F L) ∘ y = z ∘ Subtype.val from funext hy]
    exact tb.1.comp _ Subtype.val_injective)
  refine hAlgIndep.isTranscendenceBasis_of_trdeg_le_of_finite ?_
  have t := trdeg_add_eq k F (A := L)
  rw [← tb.cardinalMk_eq_trdeg, ← hTranscComp.cardinalMk_eq_trdeg, ← Cardinal.mk_congr (sumComplEquiv e), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id, add_comm (Cardinal.mk τ)] at t
  exact (Cardinal.eq_of_add_eq_add_right t (Cardinal.lt_aleph0_of_finite τ)).le

theorem valuation_jacobian_le (tb : IsTranscendenceBasis k z) (hTranscComp : IsTranscendenceBasis F (z ∘ e))
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (hDRestrict2 : ∀ i a, D (e i) a = D' i a)
    (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (O : ValuationSubring L) (o : ∀ c, algebraMap F L c ∈ O)
    (w : τ → L) (hTransc7 : IsTranscendenceBasis F w)
    (shiftDerivation : ∀ δ : Derivation k L L, (∀ c, δ (algebraMap F L c) ∈ O) → (∀ j, δ (w j) ∈ O) → ∀ a ∈ O, δ a ∈ O)
    (u : σ → L) (hu : ∀ i, u i ∈ O) : O.valuation (map_log_jacobian_det D u) ≤ O.valuation (map_log_jacobian_det D' w) := by
  classical
  choose y hy using fun b : {i // i ∉ range e} => hF b.1 b.2
  have ty := complement_isTranscendenceBasis tb hTranscComp y hy
  have hTransBasis : IsTranscendenceBasis k (extendByComplement e z w) := by
    have := (ty.sumElim_comp hTransc7).comp_equiv (sumComplEquiv e).symm
    rwa [show algebraMap F L ∘ y = fun b => z b.1 from funext hy] at this
  obtain ⟨E, hE⟩ := exists_dual_derivations9 hTransBasis
  obtain ⟨Y, hY⟩ := exists_dual_derivations9 ty
  have m : ∀ a x, E a (Sum.elim w (fun b : {i // i ∉ range e} => z b.1) x) ∈ O := fun a x => by
    rw [← extendCoords_apply, hE]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  have hEMem : ∀ a, ∀ c ∈ O, E a c ∈ O := fun a => shiftDerivation _ (fun c => by
    have := sector_and_auxiliary_inputs ty
    have q := chain_of_normal hY (IsScalarTower.toAlgHom k F L) (E a) c
    simp only [IsScalarTower.coe_toAlgHom', hy] at q
    rw [q]
    exact sum_mem fun b _ => mul_mem (m a (.inr b)) (o _)) fun j => m a (.inl j)
  rw [jacobian_eq_mul_jacobian_dual hTransBasis hE D u, jacobian_extendCoords du hDRestrict2, map_mul]
  exact mul_le_of_le_one_right' (jacobian_val_le_of_perm_bound u fun s => Finset.prod_le_one' fun b _ =>
    (O.valuation_le_one_iff _).2 (hEMem _ _ (hu b)))
end rel

end UniformBounds2.AdaptedBasisValuations
