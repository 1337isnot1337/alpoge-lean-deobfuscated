/- Reading edition
Proves exactness criteria for matrix pairs and shows that a polynomial killed by truncated
inverse symmetric power matrices is divisible by the corresponding powers of linear forms,
using coprimality of nonproportional forms.
-/

module
public import P.Auxiliary.P.PolynomialCoefficientMatrices

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels.PolynomialAction2
variable {K : Type} [Field K]

theorem surjective_of_ker_le_range_of_card {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem mem_range_of_mem_ker_of_card {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot' (f := s.mulVecLin)).2 hs))
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem truncInvSymPow_mulVec_symPowMatrix (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    truncInvSymPow g q e *ᵥ (symPowMatrix g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [truncInvSymPow, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)),
    Matrix.mul_one]

theorem trunc_mulVec_eq_zero_iff {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  constructor
  · intro h j hj
    simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩
  · intro h
    funext i
    show ∑ j, trunc K q e i j * y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [trunc]
    split_ifs with hij
    · rw [h j (by have := i.2; omega), mul_zero]
    · rw [zero_mul]

theorem exists_symPowMatrix_preimage (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = symPowMatrix g e *ᵥ y :=
  ⟨(symPowMatrix g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)), one_mulVec]⟩

theorem degree_symPow_expansion_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_linearForm_pow_mul_pow_lt g j))

private theorem factor_linear_form_pow_of_initial_zero {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (linearForm g 0 ^ (i : ℕ) * linearForm g 1 ^ (m + q - 1 - i)) =
      linearForm g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem factor_of_truncInvSymPow_eq_zero (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : truncInvSymPow g q (m + q) *ᵥ conjugationEndomorphism (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = linearForm g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := exists_symPowMatrix_preimage hg (conjugationEndomorphism (m + q) f)
  have hz := (trunc_mulVec_eq_zero_iff (q := q)).1 (by rw [← truncInvSymPow_mulVec_symPowMatrix hg, ← hy, h])
  exact ⟨_, degree_symPow_expansion_lt g _, (eq_of_coeffVector_eq hf (degree_symPow_expansion_lt g y) (by rw [hy, symPowMatrix_mulVec_eq_coeffVector])).trans (factor_linear_form_pow_of_initial_zero y hz)⟩

theorem truncInvSymPow_linearForm_mul_eq_zero (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    truncInvSymPow g q (m + q) *ᵥ conjugationEndomorphism (m + q) (linearForm g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := exists_symPowMatrix_preimage hg (conjugationEndomorphism m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : linearForm g 0 ^ q * u = ∑ i, C (y i) * (linearForm g 0 ^ (i : ℕ) * linearForm g 1 ^ (m + q - 1 - i)) := by
    rw [factor_linear_form_pow_of_initial_zero y hy, eq_of_coeffVector_eq hu (degree_symPow_expansion_lt g z) (by rw [hz, symPowMatrix_mulVec_eq_coeffVector])]
    simp [y]
  rw [key, ← symPowMatrix_mulVec_eq_coeffVector, truncInvSymPow_mulVec_symPowMatrix hg, trunc_mulVec_eq_zero_iff]
  exact hy

theorem linearForm_zero_ne_zero (hg : g.det ≠ 0) : linearForm g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [linearForm] at h0 h1
  simp [det_fin_two, h0, h1]

theorem isCoprime_linearForm_of_cross_ne {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (linearForm g 0) (linearForm g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [linearForm]
  linear_combination X * e1 + e2
end One

section InvertibleMatrices
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem natDegree_prod_erase_linearForm_le (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, linearForm (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natDegree_linear_form_pow_le _ _ _)

include hg in
theorem truncInvSymPow_prod_mul_eq_zero {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    truncInvSymPow (g v) (q v) (e + ∑ w, q w) *ᵥ conjugationEndomorphism _ ((∏ w, linearForm (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact truncInvSymPow_linearForm_mul_eq_zero (hg v) (q v) (degree_mul_lt_add (natDegree_prod_erase_linearForm_le q v) hu)

include hg in
theorem factor_prod_of_all_truncations_zero (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, truncInvSymPow (g v) (q v) (e + ∑ w, q w) *ᵥ conjugationEndomorphism _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, linearForm (g w) 0 ^ q w) * u := by
  classical
  by_cases hErrorNonneg19 : f = 0
  · exact ⟨0, by simp, by simp [hErrorNonneg19]⟩
  have hFactorization : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = linearForm (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact factor_of_truncInvSymPow_eq_zero (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, linearForm (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (isCoprime_linearForm_of_cross_ne (pairwise_first_rows_independent hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := hFactorization v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, linearForm (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (linearForm_zero_ne_zero (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact hErrorNonneg19 (by rw [hu, mul_zero])
  have hNatDegree : ∀ w, (linearForm (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [linearForm, h0]
  have hfd : f.natDegree = ∑ w, q w * (linearForm (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt hErrorNonneg19).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, hvMem⟩ := hinf
    obtain ⟨u', hu', hUnitEq⟩ := hFactorization v
    have hUnitNeZero : u' ≠ 0 := by rintro rfl; exact hErrorNonneg19 (by rw [hUnitEq, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [hUnitEq, natDegree_mul (hP v) hUnitNeZero, hNatDegree, hvMem]
    have h2 := (natDegree_lt_iff_degree_lt hUnitNeZero).2 hu'
    have h3 : ∑ w, q w * (linearForm (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hNatDegree, if_pos hvMem, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hConstNeZero : g w 0 0 ≠ 0 := fun h0 => pairwise_first_rows_independent (Finset.ne_of_mem_erase hw) (by simp [h0, hvMem])
      rw [hNatDegree, if_neg hConstNeZero, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (linearForm (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [hNatDegree, if_neg (hinf w), mul_one]
    omega
end InvertibleMatrices

end AuxiliaryTheory.LocalModels.PolynomialAction2
