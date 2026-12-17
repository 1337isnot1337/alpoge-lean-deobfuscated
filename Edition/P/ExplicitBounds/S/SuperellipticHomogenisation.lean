/- Reading edition
Homogenises a univariate polynomial with swapped variables and forms the monic equation sᴺ
minus it, proving homogeneity, nonvanishing, evaluation, degree and coordinate-dual
properties, and comparing coefficient heights.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore
open Polynomial D

section WeightedMonicForm
variable {F : Type} [Field F]

def homogenizeSwap (f : F[X]) (n : ℕ) : BinaryPolynomial F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def superellipticEquation (f : F[X]) (n N : ℕ) : (BinaryPolynomial F)[X] := X ^ N - C (homogenizeSwap f n)

theorem homogenize_swap_is_homogeneous (f : F[X]) (n : ℕ) : (homogenizeSwap f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem eval_one_homogenize_swap {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (homogenizeSwap f n) = f.eval t := by
  rw [homogenizeSwap, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem homogenize_swap_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    homogenizeSwap f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [homogenizeSwap] using h

theorem superelliptic_equation_monic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (superellipticEquation f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem superelliptic_equation_nat_degree (f : F[X]) (n N : ℕ) : (superellipticEquation f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem superelliptic_coord_dual (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : WeightedMonicForm a N (superellipticEquation f (a * N) N) where
  monic := superelliptic_equation_monic f _ hN
  deg := superelliptic_equation_nat_degree f _ N
  hom i hi := by
    rw [superellipticEquation, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hiBound3
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (homogenize_swap_is_homogeneous               f _).neg
    · by_cases hiEq : i = N
      · subst hiEq
        simp only [ite_true, hiBound3.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [hiEq, hiBound3.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem superelliptic_eval_chart {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (superellipticEquation f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [superellipticEquation, eval₂_sub, eval_one_homogenize_swap hn]

end WeightedMonicForm

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private theorem ht_neg2 (x : F) : StatementData.ht (-x) = StatementData.ht x := by
  unfold StatementData.ht; rw [Height.logHeight₁_neg]

private theorem ht_nonneg4 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem source_height_homogenize_swap {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : multivariateCoeffHeightSum (homogenizeSwap f n) = univariateCoeffHeightSum f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold multivariateCoeffHeightSum univariateCoeffHeightSum homogenizeSwap
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem nested_height_superelliptic_le {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    nestedCoeffHeightSum (superellipticEquation f n N) ≤ univariateCoeffHeightSum f := by
  classical
  have hnn : ∀ P : BinaryPolynomial F, 0 ≤ multivariateCoeffHeightSum P := fun P => Finset.sum_nonneg fun _ _ => ht_nonneg4 _
  have hsub : (superellipticEquation f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, superellipticEquation, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold nestedCoeffHeightSum
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have hZeroNeN : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair hZeroNeN]
  have hc0 : (superellipticEquation f n N).coeff 0 = -homogenizeSwap f n := by
    simp [superellipticEquation, coeff_X_pow, hZeroNeN]
  have hCoeffOne : (superellipticEquation f n N).coeff N = 1 := by
    simp [superellipticEquation, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero hZeroNeN.symm).ne']
  have hneg : multivariateCoeffHeightSum (-homogenizeSwap f n) = multivariateCoeffHeightSum (homogenizeSwap f n) := by
    unfold multivariateCoeffHeightSum
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, ht_neg2]
  have hHeightOneEqZero : multivariateCoeffHeightSum (1 : BinaryPolynomial F) = 0 := by
    unfold multivariateCoeffHeightSum
    rw [MvPolynomial.support_one]
    simp [StatementData.ht, Height.logHeight₁_one]
  rw [hc0, hCoeffOne, hneg, hHeightOneEqZero, source_height_homogenize_swap hn, add_zero]

end EffectiveMixedShimuraModelForm

end ArithBounds.EffectiveMordell2
