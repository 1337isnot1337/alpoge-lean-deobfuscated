/- Reading edition
Studies multi-indices summing to n in three variables, with raising maps and slices along
permutations. It shows symmetric power matrices are multiplicative, restrict compatibly
along raising and slicing, and dehomogenize to binary forms for permuted blocks.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace GradedReduction
open LocalModels MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem sum_exponents_eq_degree (m : WittMultiIndex n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : WittMultiIndex n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def to_exp_poly (m : WittMultiIndex n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem toFinsupp_apply3 (m : WittMultiIndex n) (i : Fin 3) : to_exp_poly m i = m.1 i := rfl

theorem toFinsupp_injective2 : Function.Injective (to_exp_poly : WittMultiIndex n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem toFinsupp_degree (m : WittMultiIndex n) : (to_exp_poly m).degree = n := by
  simp [Finsupp.degree_eq_sum, sum_exponents_eq_degree]

theorem sum_permuted_exponents (σ : Equiv.Perm (Fin 3)) (m : WittMultiIndex n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (sum_exponents_eq_degree m)

theorem eq_sum_monomial_of_homogeneous {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : WittMultiIndex n, monomial (to_exp_poly m) (f.coeff (to_exp_poly m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : to_exp_poly (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [toFinsupp_injective2.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ toFinsupp_degree m) hd).symm

def ratio_scalar_descends (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def mapVector (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, ratio_scalar_descends g r ^ a r

theorem symPow_apply_eq_coeff (g : Matrix (Fin 3) (Fin 3) K) (m m' : WittMultiIndex n) :
    homogeneousSubstitutionMatrix g n m m' = (mapVector g m'.1).coeff (to_exp_poly m) := rfl

theorem linearForm_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (ratio_scalar_descends g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem rowFormProduct_homogeneous2 (g : Matrix (Fin 3) (Fin 3) K) (m : WittMultiIndex n) :
    (mapVector g m.1).IsHomogeneous n := by
  simpa [sum_exponents_eq_degree, mapVector] using IsHomogeneous.prod Finset.univ (fun r => ratio_scalar_descends g r ^ m.1 r) _
    fun r _ => (linearForm_homogeneous g r).pow (m.1 r)

theorem rowForm_eq_X_of_single {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    ratio_scalar_descends g r = X i := by
  simp [ratio_scalar_descends, h, Pi.single_apply]

theorem prod_X_pow_eq_monomial3 (m : WittMultiIndex n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (to_exp_poly m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem monomial_eq_C_mul_prod (k : WittMultiIndex n) (c : K) :
    monomial (to_exp_poly k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [prod_X_pow_eq_monomial3, C_mul_monomial, mul_one]

theorem homogeneous_substitution_matrix_one : homogeneousSubstitutionMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [symPow_apply_eq_coeff, mapVector, ratio_scalar_descends, Matrix.one_apply, prod_X_pow_eq_monomial3, coeff_monomial,
    toFinsupp_injective2.eq_iff, eq_comm]

theorem aeval_rowForm_eq_mul (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (ratio_scalar_descends γ) (ratio_scalar_descends g r) = ratio_scalar_descends (g * γ) r := by
  simp only [ratio_scalar_descends, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem homogeneous_substitution_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) :
    homogeneousSubstitutionMatrix (g * γ) n = homogeneousSubstitutionMatrix γ n * homogeneousSubstitutionMatrix g n := by
  ext m m'
  have hc : mapVector (g * γ) m'.1 = ∑ k : WittMultiIndex n, C ((mapVector g m'.1).coeff (to_exp_poly k)) * mapVector γ k.1 := by
    simpa only [map_sum, monomial_eq_C_mul_prod, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_rowForm_eq_mul, mapVector] using congrArg (aeval (ratio_scalar_descends γ)) (eq_sum_monomial_of_homogeneous (rowFormProduct_homogeneous2 g m'))
  simp only [symPow_apply_eq_coeff, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : WittMultiIndex n) : WittMultiIndex (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, sum_exponents_eq_degree])

theorem up_apply (i : Fin 3) (m : WittMultiIndex n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_injective (i : Fin 3) : Function.Injective (up i : WittMultiIndex n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [up_apply] using congrFun (congrArg Subtype.val h) k

theorem exists_up_of_ne_zero {i : Fin 3} {m : WittMultiIndex (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, sum_exponents_eq_degree]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem symPow_up_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : WittMultiIndex n) : homogeneousSubstitutionMatrix g (n + 1) (up i m) (up r m') = homogeneousSubstitutionMatrix g n m m' := by
  have hcol : mapVector g (up r m').1 = mapVector g m'.1 * X i := by
    simp only [mapVector, up_apply, pow_add, Finset.prod_mul_distrib]
    simp [← rowForm_eq_X_of_single h, pow_ite]
  have he : to_exp_poly (up i m) = to_exp_poly m + Finsupp.single i 1 := by
    ext k
    simp [up_apply, Finsupp.single_apply, eq_comm]
  rw [symPow_apply_eq_coeff, symPow_apply_eq_coeff, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem symPow_action_up_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : WittMultiIndex (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    act2 W (homogeneousSubstitutionMatrix g (n + 1)) y ∘ up i = act2 W (homogeneousSubstitutionMatrix g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, arithmeticAction_apply]
  refine (Fintype.sum_of_injective (up r) (up_injective r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (exists_up_of_ne_zero h0)), smul_zero]
  · rw [symPow_up_of_single_row h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : WittMultiIndex n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_zero : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_one : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_two : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem ext_of_permuted_zero_two (σ : Equiv.Perm (Fin 3)) {m m' : WittMultiIndex n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := sum_permuted_exponents σ m
    have := sum_permuted_exponents σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← slice_zero σ hd r, ← slice_zero σ hd r', h])

theorem exists_slice_of_third_eq (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : WittMultiIndex n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := sum_permuted_exponents σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, ext_of_permuted_zero_two σ ?_ ?_⟩
  · rw [slice_zero]
  · rw [slice_two, h]

open Polynomial in
def dehomogenizePermuted (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem dehomogenizePermuted_monomial (τ : Equiv.Perm (Fin 3)) (k : WittMultiIndex n) (c : K) :
    dehomogenizePermuted K τ (monomial (to_exp_poly k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [monomial_eq_C_mul_prod, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [dehomogenizePermuted, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem coeff_dehomogenizePermuted (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : WittMultiIndex n) : ((dehomogenizePermuted K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (to_exp_poly m) := by
  conv_lhs => rw [eq_sum_monomial_of_homogeneous hf]
  simp only [map_sum, dehomogenizePermuted_monomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (ext_of_permuted_zero_two τ h0 h2) hk

def IsPermutedBlock (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem IsPermutedBlock.dehomogenize_rowFormProduct (hg : IsPermutedBlock g σ τ h) (a : Fin 3 → ℕ) : dehomogenizePermuted K τ (mapVector g a) =
    Polynomial.monomial (a (σ 2)) (linearForm h 0 ^ a (σ 0) * linearForm h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, dehomogenizePermuted K τ (ratio_scalar_descends g (σ j)) =
      ![Polynomial.C (linearForm h 0), Polynomial.C (linearForm h 1), Polynomial.X] j := by
    intro j
    rw [ratio_scalar_descends, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, dehomogenizePermuted, linearForm, Polynomial.algebraMap_apply]
  rw [mapVector, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem IsPermutedBlock.symPow_action_slice (hg : IsPermutedBlock g σ τ h) {d : ℕ} (hd : d ≤ n) (y : WittMultiIndex n → W) :
    act2 W (homogeneousSubstitutionMatrix g n) y ∘ slice τ hd = act2 W (symPowMatrix h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : WittMultiIndex n), homogeneousSubstitutionMatrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (linearForm h 0 ^ m'.1 (σ 0) * linearForm h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [symPow_apply_eq_coeff, ← coeff_dehomogenizePermuted τ (rowFormProduct_homogeneous2 g m') (slice τ hd r), hg.dehomogenize_rowFormProduct,
      slice_two, slice_zero, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, arithmeticAction_apply, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (exists_slice_of_third_eq σ hd h2) hx) fun x => ?_).symm
  simp [slice_zero, slice_one, slice_two, symPowMatrix]

end GradedReduction
end AuxiliaryTheory.PrimeCoordinates
