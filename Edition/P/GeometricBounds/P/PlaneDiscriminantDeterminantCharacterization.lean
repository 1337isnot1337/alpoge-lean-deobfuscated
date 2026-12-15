/- Reading edition
Shows that a resultant-style determinant of a homogeneous ternary form specializes
functorially and vanishes over algebraically closed fields precisely when the gradient has
a nontrivial zero, establishing plane discriminant existence.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PlaneCurveDiscriminantMatrix
import P.GeometricBounds.D.DivisionMatrixDeterminant
import P.GeometricBounds.D.DiscriminantHomogeneity
import P.GeometricBounds.D.DiscriminantCoefficientBound

noncomputable section

open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

open ComplexBranchEstimates.DiscriminantExists.PlaneCurveDiscriminant ComplexBranchEstimates.DiscriminantExists.DivisionMatrixDeterminant
  ComplexBranchEstimates.DiscriminantExists.DiscriminantHomogeneity ComplexBranchEstimates.DiscriminantExists.DiscriminantCoefficientBound2


variable {R : Type*} [CommRing R]

private theorem mem_antidiag_iff_degree_eq {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ degreeAntidiag n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_exponents_add_one_eq_pred {δ : ℕ} (hδ : 2 ≤ δ) (α : degreeAntidiag (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem eq_sum_monomialsOfDegree {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ degreeAntidiag n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (mem_antidiag_iff_degree_eq.2 h')

private theorem map_monomialSplit {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (divisionPart n α F j) = divisionPart n α (map φ F) j := by
  simp only [divisionPart, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem resultantRow_map {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : DiscRowIndex δ) :
    discRowPoly δ (map φ G) r = map φ (discRowPoly δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [discRowPoly, pderiv_map]
  · simp only [discRowPoly]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [derivMatrix2, map_monomialSplit, pderiv_map]

private theorem map_universalForm_eq_self {L : Type} [CommRing L] {δ : ℕ} {G : CoordDual L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (genericForm δ) = G := by
  conv_rhs => rw [eq_sum_monomialsOfDegree hG]
  simp [genericForm, map_sum, map_monomial]

private theorem value_discriminantPoly_eq_det {L : Type} [CommRing L] {δ : ℕ} {G : CoordDual L}
    (hG : G.IsHomogeneous δ) : coeffInvariant (discriminantPoly δ) G = (squareSylvester δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : coeffInvariant (discriminantPoly δ) G = ψ (discriminantPoly δ) := rfl
  rw [this, discriminantPoly, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, squareSylvester, coeffMatrix11,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← map_universalForm_eq_self hG]
  rw [resultantRow_map, coeff_map]

private theorem sum_coeff_mul_eval_monomial_eq_eval {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : degreeAntidiag n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [eq_sum_monomialsOfDegree hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (degreeAntidiag n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem eval_resultantRow_zero_of_grad_zero {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : CoordDual L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (hDerivZero14 : evalGradient G x = 0)
    (r : DiscRowIndex δ) : eval x (discRowPoly δ G r) = 0 := by
  have hPartialZero : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [evalGradient, coe_aeval_eq_eval] using congrFun hDerivZero14 i
  rcases r with ⟨i, β⟩ | α
  · simp [discRowPoly, hPartialZero]
  · exact eval_det_eq_zero_of_common_zero (fun i => hG.pderiv) (sum_exponents_add_one_eq_pred hδ α) hx hPartialZero

private theorem degree_eq_sub_three_of_mem {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ adjointExponents δ) :
    β.degree = δ - 3 := by
  unfold adjointExponents at h
  split_ifs at h
  · exact mem_antidiag_iff_degree_eq.1 h
  · simp at h

private theorem resultantRow_coeff_eq_zero_of_smooth {L : Type} [Field L] [IsAlgClosed L] (hPlane : PlaneIntersectionAndSyzygies)
    (hSo : DeterminantIdealProperty) {δ : ℕ} (hδ : 2 ≤ δ) {G : CoordDual L} (hG : G.IsHomogeneous δ)
    (hPartialZero : ∀ x : Fin 3 → L, evalGradient G x = 0 → x = 0) (c : DiscRowIndex δ → L)
    (hc : ∑ r, c r • discRowPoly δ G r = 0) : c = 0 := by
  set F : Fin 3 → CoordDual L := fun i => pderiv i G with hFDef
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    hPartialZero x (funext fun i => by simpa [evalGradient, coe_aeval_eq_eval] using hx i)
  have hcInr : ∀ α : degreeAntidiag (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra hNonzero
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : DiscRowIndex δ),
        c r • (monomial α.1 1 * discRowPoly δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply monomial_mul_det_mem_span hF (sum_exponents_add_one_eq_pred hδ α')
        · have := sum_exponents_add_one_eq_pred hδ α; have := sum_exponents_add_one_eq_pred hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * discRowPoly δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * discRowPoly δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply monomial_mul_det_not_mem_span hSo hF (sum_exponents_add_one_eq_pred hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hNonzero, C_1, one_mul] at this
    exact this
  have hcInl : ∀ i (β : adjointExponents δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → CoordDual L := fun i => ∑ β : adjointExponents δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (hPlane L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (degree_eq_sub_three_of_mem β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [hcInr, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [discRowPoly]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact hcInl i β
  · exact hcInr α

private theorem resultant_det_eq_zero_iff_singular {L : Type} [Field L] [IsAlgClosed L] (hPlane : PlaneIntersectionAndSyzygies)
    (hSo : DeterminantIdealProperty) {δ : ℕ} (hδ : 2 ≤ δ) {G : CoordDual L} (hG : G.IsHomogeneous δ) :
    (squareSylvester δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), evalGradient G x = 0 := by
  have hBound := disc_row_poly_homogeneous hδ hG
  constructor
  · intro hAssume
    by_contra hno
    push Not at hno
    have hPartialZero : ∀ x, evalGradient G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, hvNe, hvMul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hAssume
    apply hvNe
    have hc := resultantRow_coeff_eq_zero_of_smooth hPlane hSo hδ hG hPartialZero (fun r => v ((colRowEquiv δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (colRowEquiv δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ degreeAntidiag (2 * δ - 4)
      · have := congrFun hvMul ⟨ν, hν⟩
        simp only [vecMul, dotProduct, squareSylvester, coeffMatrix11, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (colRowEquiv δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(hBound r).coeff_eq_zero fun h => hν (mem_antidiag_iff_degree_eq.2 h), mul_zero]
  · rintro ⟨x, hx, hDerivZero14⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ degreeAntidiag (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [mem_antidiag_iff_degree_eq, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, squareSylvester, coeffMatrix11, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [sum_coeff_mul_eval_monomial_eq_eval (hBound _) x]
      exact eval_resultantRow_zero_of_grad_zero hδ hG hx hDerivZero14 _

theorem exists_plane_discriminant : DiscriminantExistenceReduction := by
  intro hPlane hSo δ hδ
  refine ⟨discriminantPoly δ, discriminant_poly_homogeneous hδ,
    discriminant_coeff_sum_le hδ, fun L _ _ G hG => ?_⟩
  rw [value_discriminantPoly_eq_det hG]
  exact resultant_det_eq_zero_iff_singular hPlane hSo hδ hG

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
