/- Reading edition
Bounds degrees and coefficient absolute sums of entries and determinants of polynomial
matrices, then deduces an explicit size bound for the characteristic polynomial of a
matrix with bounded entries. The name hDegLeOne states a coefficient norm bound, not a
degree bound. The name hDegLe93 states two degree bounds in different proofs. Bounded2
is a shared bound predicate.
-/

module
public import P.Vojta.A.AlgebraicSizeArithmeticReduction
public import P.Arithmetic.C.CoefficientL1NormSubmultiplicative

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial ArithmeticCore.UniformSelection.ExplicitInequalities2

private def coeffL1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_l1_norm_neg {σ : Type} (P : MvPolynomial σ ℤ) : coeffL1Norm (-P) = coeffL1Norm P := by
  simp [coeffL1Norm, support_neg]

private theorem coeffAbsSum_unit_smul {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm (u • P) = coeffL1Norm P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, coeff_l1_norm_neg]

private theorem coeff_l1_norm_prod_le_pow_card {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, coeffL1Norm (f i) ≤ B) : coeffL1Norm (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (coeff_l1_mul_le σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem coeffAbsSum_rename_some {τ : Type} (P : MvPolynomial τ ℤ) :
    coeffL1Norm (rename (Option.some : τ → Option τ) P) = coeffL1Norm P := by
  classical
  unfold coeffL1Norm
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem optionEquivLeft_symm_C {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coeff_l1_norm_coeff_option_equiv_left_le {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    coeffL1Norm ((optionEquivLeft ℤ τ P).coeff k) ≤ coeffL1Norm P := by
  classical
  unfold coeffL1Norm
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem char_matrix_entry_bound {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : Bounded2 s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      coeffL1Norm ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have hDegLeOne : coeffL1Norm (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (sum_nat_abs_coeff_monomial3 (Finsupp.single none 1) 1).le
    · simp [coeffL1Norm]
  have hDegLe93 : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (hDegLe93.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (sum_nat_abs_coeff_add_le16 _ _).trans ?_
    change coeffL1Norm _ + coeffL1Norm _ ≤ _
    rw [coeff_l1_norm_neg, coeffAbsSum_rename_some, pow_succ]
    have h2 : coeffL1Norm P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem det_degree_and_coeffAbsSum_bound {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ coeffL1Norm (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      coeffL1Norm A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (sum_nat_abs_coeff_sum_le4 _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, coeffL1Norm (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [coeffAbsSum_unit_smul]
          exact coeff_l1_norm_prod_le_pow_card _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem factorial_mul_pow_le_two_pow_sq (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem characteristic_polynomial_bound_holds : CharacteristicPolynomialBound := by
  intro τ ι _ _ M s hM
  set N := Fintype.card ι
  let A : Matrix ι ι (MvPolynomial (Option τ) ℤ) := fun i j => (optionEquivLeft ℤ τ).symm (Matrix.charmatrix M i j)
  have hA : M.charpoly = optionEquivLeft ℤ τ A.det := by
    have h : ((optionEquivLeft ℤ τ : MvPolynomial (Option τ) ℤ →+* Polynomial (MvPolynomial τ ℤ))).mapMatrix A =
        Matrix.charmatrix M := by
      ext i j : 1
      exact (optionEquivLeft ℤ τ).apply_symm_apply (Matrix.charmatrix M i j)
    rw [Matrix.charpoly, ← h, ← RingHom.map_det]
    rfl
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ coeffL1Norm (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, optionEquivLeft_symm_C]
      split_ifs <;> simp
    rw [h]
    exact char_matrix_entry_bound s (i = j) (M i j) (hM i j)
  obtain ⟨hDegLe93, hnorm⟩ := det_degree_and_coeffAbsSum_bound A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (hDegLe93.trans (by nlinarith))
  · rw [hA]
    exact (coeff_l1_norm_coeff_option_equiv_left_le _ _).trans (hnorm.trans (factorial_mul_pow_le_two_pow_sq N s))

end ArithmeticCore.V.Vojta.Size2
