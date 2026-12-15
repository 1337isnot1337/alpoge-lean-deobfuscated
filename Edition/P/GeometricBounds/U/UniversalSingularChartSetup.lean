/- Reading edition
Constructs the universal homogeneous ternary form on an affine chart, its singular-point
ideal, and a projection annihilating the discriminant while preserving affine Hessian
entries and proving nonvanishing Hessian determinant.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.H.HomogeneousChartLinearization
import P.GeometricBounds.P.PlaneDiscriminantAtChartSingularities

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open ChartLinearization ChartSingularDiscriminant

namespace UniversalSingularChart

abbrev UniversalVar : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev UniversalCoeffRing : Type := MvPolynomial UniversalVar ℤ

def chartPoint2 (i : Fin 3) : Fin 3 → UniversalCoeffRing := fun j => if j = i then 1 else X (Sum.inl j)

def universalForm (δ : ℕ) : CoordDual UniversalCoeffRing :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def singularIdeal (i : Fin 3) (δ : ℕ) : Ideal UniversalCoeffRing :=
  Ideal.span (insert (eval (chartPoint2 i) (universalForm δ))
    (Set.range fun j => eval (chartPoint2 i) (pderiv j (universalForm δ))))

def specialize {R : Type} [CommRing R] (G : CoordDual R) (x : Fin 3 → R) : UniversalCoeffRing →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem mem_finsuppAntidiag_iff_degree2 {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_monomial_coeff_eq_of_homogeneous {R : Type} [CommRing R] {δ : ℕ} {P : CoordDual R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [mem_finsuppAntidiag_iff_degree2]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem map_universalForm_eq {R : Type} [CommRing R] {δ : ℕ} (φ : UniversalCoeffRing →+* R) {P : CoordDual R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (universalForm δ) = P := by
  conv_rhs => rw [← sum_monomial_coeff_eq_of_homogeneous hP]
  simp only [universalForm, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (mem_finsuppAntidiag_iff_degree2.mp hm)]

private theorem genericPoly_coeff2 {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (universalForm δ).coeff m = X (Sum.inr m) := by
  classical
  rw [universalForm, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [mem_finsuppAntidiag_iff_degree2.mpr hm]

private theorem map_eval_eq_eval_map2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : CoordDual R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem map_specialize_universalForm2 {R : Type} [CommRing R] {δ : ℕ} {G : CoordDual R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (universalForm δ) = G :=
  map_universalForm_eq _ hG fun m _ => by simp [specialize]

theorem specialize_eval_chartPoint {R : Type} [CommRing R] {i : Fin 3} (G : CoordDual R) {x : Fin 3 → R}
    (hx : x i = 1) (p : CoordDual UniversalCoeffRing) :
    specialize G x (eval (chartPoint2 i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ chartPoint2 i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [chartPoint2, hx]
    · simp [chartPoint2, h, specialize]
  rw [map_eval_eq_eval_map2, hc]

def universalShift (i : Fin 3) (δ : ℕ) : UniversalCoeffRing →+* UniversalCoeffRing :=
  eval₂Hom (Int.castRingHom UniversalCoeffRing) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i)).coeff m)

theorem universalForm_isHomogeneous (δ : ℕ) : (universalForm δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree2.mp hm)

theorem map_singularProj_universalForm (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (universalShift i δ) (universalForm δ) = universalForm δ - homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i) :=
  map_universalForm_eq _ ((universalForm_isHomogeneous δ).sub (initialPart_isHomogeneous i _ _ hδ)) fun m hm => by
    simp [universalShift, genericPoly_coeff2 hm]

theorem singularProj_chartPoint (i j : Fin 3) (δ : ℕ) : universalShift i δ (chartPoint2 i j) = chartPoint2 i j := by
  by_cases h : j = i
  · simp [chartPoint2, h]
  · simp only [chartPoint2, h, ↓reduceIte, universalShift, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem singularProj_comp_chartPoint (i : Fin 3) (δ : ℕ) : universalShift i δ ∘ chartPoint2 i = chartPoint2 i := by
  funext j
  exact singularProj_chartPoint i j δ

private theorem initialPart_coeff_mem_singularIdeal (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i)).coeff m ∈ singularIdeal i δ := by
  have hCoeffAdd : ∀ p q : CoordDual UniversalCoeffRing, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [homogenizedLinearApproximation, hCoeffAdd, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem sub_singularProj_mem_singularIdeal (i : Fin 3) (δ : ℕ) (p : UniversalCoeffRing) : p - universalShift i δ p ∈ singularIdeal i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [universalShift]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - universalShift i δ p * universalShift i δ (X v) =
      (p - universalShift i δ p) * X v + universalShift i δ p * (X v - universalShift i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [universalShift]
    · simpa [universalShift] using initialPart_coeff_mem_singularIdeal i δ m

theorem singularProj_hessian_entry {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    universalShift i δ (eval (chartPoint2 i) (pderiv j (pderiv k (universalForm δ)))) =
      eval (chartPoint2 i) (pderiv j (pderiv k (universalForm δ))) := by
  rw [map_eval_eq_eval_map2, singularProj_comp_chartPoint, ← pderiv_map, ← pderiv_map, map_singularProj_universalForm i hδ, map_sub, map_sub,
    pderiv_pderiv_initialPart_eq_zero δ _ _ hj hk, sub_zero]

theorem singularProj_discriminant_eq_zero {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsPlaneDiscriminant δ Δ) : universalShift i δ (coeffInvariant Δ (universalForm δ)) = 0 := by
  rw [← value_map3, map_singularProj_universalForm i hδ]
  have hp : chartPoint2 i i = 1 := by simp [chartPoint2]
  exact discriminant_zero_of_chart_singular hΔ _ (chartPoint2 i) i
    ((universalForm_isHomogeneous δ).sub (initialPart_isHomogeneous i _ _ hδ)) hp
    (eval_sub_initialPart_eq_zero δ _ hp) fun k hk => eval_pderiv_sub_initialPart_eq_zero δ _ hp hk

private def nodalTestForm (i : Fin 3) (δ : ℕ) : CoordDual ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem universal_hessian_det_ne_zero (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (chartPoint2 i) (pderiv (i + 1) (pderiv (i + 1) (universalForm δ))) *
        eval (chartPoint2 i) (pderiv (i + 2) (pderiv (i + 2) (universalForm δ))) -
      eval (chartPoint2 i) (pderiv (i + 1) (pderiv (i + 2) (universalForm δ))) *
        eval (chartPoint2 i) (pderiv (i + 2) (pderiv (i + 1) (universalForm δ))) ≠ 0 := by
  intro h
  let ψ : UniversalCoeffRing →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (nodalTestForm i δ).coeff m)
  have hT : (nodalTestForm i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [nodalTestForm]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have hMapEq : map ψ (universalForm δ) = nodalTestForm i δ := map_universalForm_eq ψ hT fun m _ => by simp [ψ]
  have hPsiComp : ψ ∘ chartPoint2 i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [chartPoint2, hj]
    · simp [chartPoint2, hj, ψ]
  have key : ∀ j k, ψ (eval (chartPoint2 i) (pderiv j (pderiv k (universalForm δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (nodalTestForm i δ))) := by
    intro j k
    rw [map_eval_eq_eval_map2, hPsiComp, ← pderiv_map, ← pderiv_map, hMapEq]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [nodalTestForm, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem exists_decomp_of_mem_singularIdeal {i : Fin 3} {δ : ℕ} {p : UniversalCoeffRing} (hp : p ∈ singularIdeal i δ) :
    ∃ (a : UniversalCoeffRing) (b : Fin 3 → UniversalCoeffRing), p = eval (chartPoint2 i) (universalForm δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (chartPoint2 i) (pderiv j (universalForm δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : chartPoint2 i i = 1 := by simp [chartPoint2]
  have euler : eval (chartPoint2 i) (pderiv i (universalForm δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      chartPoint2 i j * eval (chartPoint2 i) (pderiv j (universalForm δ)) = δ * eval (chartPoint2 i) (universalForm δ) := by
    have e := congrArg (eval (chartPoint2 i)) (universalForm_isHomogeneous δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * chartPoint2 i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (chartPoint2 i) (pderiv j (universalForm δ)) *
      (c j - c i * chartPoint2 i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (chartPoint2 i) (pderiv j (universalForm δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), chartPoint2 i j * eval (chartPoint2 i) (pderiv j (universalForm δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end UniversalSingularChart

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
