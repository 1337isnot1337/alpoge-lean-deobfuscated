import RationalAbc.LocalEstimate.ProjectiveNodes
import RationalAbc.LocalEstimate.JetMultiples

/-!
# Pulling back constraints and their monomial shifts

A local lower triangular coordinate change takes X to a multiple
of X. Hence every coefficient contributed by the i-th column has
index at least i, where the filtration allows a larger subspace.
This gives inclusion of constraints with O = ⊥. For their span
(also O = ⊥), each monomial shift pulls back to a combination of
allowed shifts. For this second step we use an infinite field to
compare matrices by evaluation. These are the finite numerator
calculations for P.M12300 lines 102–107 using the formulas in
P.M91655 lines 28–33.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem triangular_product {e : ℕ} (A : Fin e → M.Sub Unit) (mono : Monotone A)
    {H : Matrix (Fin 2) (Fin 2) K} (hH : H 0 1 = 0) :
    (productSpace A).map (changeMatrix H e) ≤ productSpace A := by
  rintro _ ⟨x, hx, rfl⟩
  refine GapFrame.product_test.2 fun j => ?_
  rw [matrixAction_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases le_or_gt i j with hij | hij
  · exact Submodule.smul_mem _ _ (Submodule.comap_mono (mono hij) (GapFrame.product_test.1 hx i))
  have factor : X ∣ linearForm H 0 := by simp [linearForm, hH]
  have zero : changeMatrix H e j i = 0 :=
    X_pow_dvd_iff.1 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd factor (i : ℕ)) _) j hij
  rw [zero, zero_smul]
  exact zero_mem _

variable {g : Matrix (Fin 2) (Fin 2) K} {σ τ : OnePoint K → OnePoint K}
  (h : Moves g σ τ) (N : Finset (OnePoint K)) (R : ℕ)
  (z : OnePoint K → LatticeFiltration (M.Sub Unit))

include h in
theorem Moves.pull_constraints (e : ℕ) :
    (constraints N τ R ⊥ (fun v => (z v).step) e).map (changeMatrix g e) ≤
      constraints N σ R ⊥ (fun v => (z v).step) e := by
  simp only [constraints, Sub.pow_bot, sup_bot_eq]
  refine le_iInf fun v => ?_
  obtain ⟨H, tri, _, eq⟩ := h.local_matrix v
  refine (Sub.map_mono2 _ (iInf_le _ v)).trans ?_
  rw [Sub.map_map, ← changeMatrix_mul, eq, changeMatrix_mul, ← Sub.map_map]
  apply Sub.map_mono2
  refine triangular_product _ (fun i j hij => (z v).anti ?_) tri
  exact sub_le_sub_left (Nat.cast_le.2 hij) _

variable [Infinite K]

/-- Pull back X^i Y^(n-i) and set Y = 1. The resulting polynomial q
has ordinary degree at most n. -/
theorem change_shift (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) {i n : ℕ} (hi : i ≤ n) :
    ∃ q : K[X], q.natDegree ≤ n ∧
      changeMatrix g (e + n) * multiply (X ^ i) e (e + n) =
        multiply q e (e + n) * changeMatrix g e := by
  let q := linearForm g 0 ^ i * linearForm g 1 ^ (n - i)
  have deg : q.natDegree ≤ n := natDegree_mul_le.trans
    ((Nat.add_le_add (degree_linearForm_pow g 0 i) (degree_linearForm_pow g 1 (n - i))).trans
      (Nat.add_sub_cancel' hi).le)
  refine ⟨q, deg, ?_⟩
  have eq (p : K × K) : homogeneousAt (onPair g p) n (X ^ i) = (1 : K) * homogeneousAt p n q := by
    have val := homogeneousAt_mul p (degree_linearForm_pow g 0 i) (degree_linearForm_pow g 1 (n - i))
    rw [Nat.add_sub_cancel' hi, homogeneousAt_linearForm_pow, homogeneousAt_linearForm_pow] at val
    rw [one_mul, show homogeneousAt p n q = _ from val]
    exact eval_monomial (onPair g p) (⟨i, by omega⟩ : Fin (n + 1))
  simpa only [one_smul] using change_multiply g e (q := X ^ i) (by rwa [natDegree_X_pow]) deg 1 eq

include h in
theorem Moves.pull_span {e f : ℕ} (le : e ≤ f) :
    (span N τ R ⊥ (fun v => (z v).step) e f).map (changeMatrix g f) ≤
      span N σ R ⊥ (fun v => (z v).step) e f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Sub.map_le_iff_le_comap3, span, Sub.pow_bot, sup_bot_eq]
  refine iSup_le fun i => Sub.map_le_iff_le_comap3.1 ?_
  obtain ⟨q, deg, eq⟩ := change_shift g e (i := i) (n := n) (by have := i.2; omega)
  rw [Sub.map_map, eq, ← Sub.map_map]
  refine (Sub.map_mono2 _ (h.pull_constraints N R z e)).trans ?_
  refine GapFrame.polynomial_of_monomials ?_ (Nat.add_le_add_left deg e)
  intro j hj
  rw [span, Sub.pow_bot, sup_bot_eq]
  exact le_iSup (fun k : Fin (e + n - e + 1) =>
    (constraints N σ R ⊥ (fun v => (z v).step) e).map (multiply (X ^ (k : ℕ)) e (e + n))) ⟨j, by omega⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
