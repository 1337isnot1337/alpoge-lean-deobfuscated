/- Reading edition
Characterizes membership in indexed product submodules and computes pullbacks of branch
spaces under shift and polynomial multiplication matrices, showing same-direction linear
forms shift indices while transverse products preserve monotone branch spaces.
-/

module

public import P.ZeroEstimates.S.ShiftChainSubmoduleConstruction
public import P.Auxiliary.T.TransformedFamilyShiftStability
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.B.BlockProductsAndDimension
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.P.PolynomialCoefficientMatrices
public import P.Auxiliary.J.JetIntersectionDimensionRecursion

@[expose] public section

noncomputable section
open Polynomial
namespace ZeroEstimates
open AuxiliaryTheory LocalModels Determinant2

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem mem_prod_sub_iff {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (productSub A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold productSub
  rw [Truncation.mem_iInf_iff]
  refine forall_congr' fun j => ?_
  have h : act2 M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show act2 M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem comap_shift_transformed_family (U : ℕ → M.Sub Unit) (e : ℕ) :
    (transformedFamily U (e + 1)).comap2 (shiftMatrix (1 : K) 0 e) = transformedFamily (fun j => U (j + 1)) e := by
  have hX : shiftMatrix (1 : K) 0 e = multMatrix (X ^ 1 : K[X]) e (e + 1) := by
    rw [shiftMatrix_eq_multMatrix]; simp
  ext x
  show act2 M.W (shiftMatrix (1 : K) 0 e) x ∈ (transformedFamily U (e + 1)).1 ↔ x ∈ (transformedFamily (fun j => U (j + 1)) e).1
  rw [hX, mul_X_action_eq_cons_zero]
  simp only [transformedFamily]
  rw [mem_prod_sub_iff, mem_prod_sub_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem comap_shift_branch_space {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (branchSpace g U (e + 1)).comap2 (shiftMatrix (g 0 0) (g 0 1) e) = branchSpace g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (symPowMatrix g n).det := fun n => (det_symPowMatrix_ne_zero hg n).isUnit
  have key : shiftMatrix (g 0 0) (g 0 1) e * symPowMatrix g e = symPowMatrix g (e + 1) * shiftMatrix (1 : K) 0 e := by
    rw [shiftMatrix_mul_symPowMatrix hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have hInvFactorEq : (symPowMatrix g (e + 1))⁻¹ * shiftMatrix (g 0 0) (g 0 1) e = shiftMatrix (1 : K) 0 e * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + 1))⁻¹ * shiftMatrix (g 0 0) (g 0 1) e
        = (symPowMatrix g (e + 1))⁻¹ * (shiftMatrix (g 0 0) (g 0 1) e * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = shiftMatrix (1 : K) 0 e * (symPowMatrix g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [branchSpace]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    SubmoduleModel.Sub.comap_comap2, hInvFactorEq, ← SubmoduleModel.Sub.comap_comap2, comap_shift_transformed_family]

theorem comap_mult_pow_self_branch_space {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (branchSpace g U e'').comap2 (multMatrix (linearForm g 0 ^ m) e e'') = branchSpace g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (linearForm g 0 ^ m).natDegree + e ≤ e + m := by
      have := PolynomialAction2.natDegree_linear_form_pow_le g 0 m; omega
    rw [pow_succ', ← Truncation.mulMatrix_mul_mulMatrix (linearForm g 0) hp (e + (m + 1)), ← SubmoduleModel.Sub.comap_comap2]
    have hl : multMatrix (linearForm g 0) (e + m) (e + (m + 1)) = shiftMatrix (g 0 0) (g 0 1) (e + m) :=
      (shiftMatrix_eq_multMatrix _ _ _).symm
    rw [hl]
    erw [comap_shift_branch_space hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem comap_mult_pow_other_branch_space {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (branchSpace g U e'').comap2 (multMatrix (linearForm g' 0 ^ m) e e'') = branchSpace g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (linearForm g' 0 ^ m).natDegree + e ≤ e + m := by
      have := PolynomialAction2.natDegree_linear_form_pow_le g' 0 m; omega
    rw [pow_succ', ← Truncation.mulMatrix_mul_mulMatrix (linearForm g' 0) hp (e + (m + 1)), ← SubmoduleModel.Sub.comap_comap2]
    have hl : multMatrix (linearForm g' 0) (e + m) (e + (m + 1)) = shiftMatrix (g' 0 0) (g' 0 1) (e + m) :=
      (shiftMatrix_eq_multMatrix _ _ _).symm
    rw [hl]
    erw [comap_shiftMatrix_symPowMap hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem comap_mult_prod_other_branch_space {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (coeffVec : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * coeffVec w 0 1 - g 0 1 * coeffVec w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (branchSpace g U e'').comap2 (multMatrix (∏ w ∈ S, linearForm (coeffVec w) 0 ^ s w) e e'') = branchSpace g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, linearForm (coeffVec w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => linearForm (coeffVec w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (linearForm (coeffVec w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => PolynomialAction2.natDegree_linear_form_pow_le _ 0 _
      omega
    rw [← Truncation.mulMatrix_mul_mulMatrix _ hp e'', ← SubmoduleModel.Sub.comap_comap2,
      comap_mult_pow_other_branch_space hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end ZeroEstimates
