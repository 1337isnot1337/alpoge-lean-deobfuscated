import RationalAbc.LocalEstimate.SectionRows
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Terminal Hermite interpolation at integer nodes

Project 11, P.M24916:55–61 via P.M86677:103–118. Here the nodes are
finite, all multiplicities equal 2ρ and the matrix is square.
A scalar polynomial of degree below 2kρ whose first 2ρ translated
coefficients vanish at every node is divisible by a polynomial
of degree 2kρ, hence is zero. A right inverse over the field then
gives surjectivity for the full valued space.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.SubmoduleModel Matrix Polynomial
open Preliminary.Exchange.ProjectiveInterpolation.JetSteps
open Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K] {k e : ℕ}

private def form (x : Fin e → K) : K[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem coefficient_form (x : Fin e → K) (i : Fin e) : (form x).coeff i = x i := by
  simp only [form, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem degree_form (x : Fin e → K) : (form x).degree < e := by
  refine (degree_lt_iff_coeff_zero _ _).mpr fun m hm => ?_
  rw [form, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)]

private theorem expand_at (n : ℤ) (x : Fin e → K) :
    form x = ∑ j : Fin e, C ((localMatrix K n e).mulVec x j) * (X - C (n : K)) ^ (j : ℕ) := by
  let u := (localMatrix K n e).mulVec x
  have eq : (changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e).mulVec u = x := by
    unfold u
    rw [Matrix.mulVec_mulVec, (local_inverse (K := K) n e).2, one_mulVec]
  ext m
  rw [Polynomial.finsetSum_coeff]
  by_cases h : m < e
  · let i : Fin e := ⟨m, h⟩
    refine (coefficient_form x i).trans ((congrFun eq i).symm.trans ?_)
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have coeff : changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e i j =
        ((X - C (n : K)) ^ (j : ℕ)).coeff m := by
      simp [changeMatrix, nodeMatrix, linearForm, i, sub_eq_add_neg]
    rw [coeff, coeff_C_mul, mul_comm]
  · rw [(degree_lt_iff_coeff_zero _ _).mp (degree_form x) m (le_of_not_gt h)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using (show (j : ℕ) < m by omega)

/-- The truncated translated coefficients force divisibility by the
full product of the pairwise coprime powers. -/
theorem hermite_injective (N : Fin k → ℤ) (ρ : ℕ)
    (inj : Function.Injective (fun i => (N i : K))) :
    Function.Injective ((rows N ρ (2 * (k * ρ))).map (Int.castRingHom K)).mulVec := by
  let e := 2 * (k * ρ)
  let T := (rows N ρ e).map (Int.castRingHom K)
  have ker : ∀ x : Fin e → K, T.mulVec x = 0 → x = 0 := by
    intro x zero
    let Q := halfModulus (fun v => (N v : K)) (fun _ => 2 * ρ)
    have div : Q ∣ form x := by
      unfold Q halfModulus
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab => (pairwise_coprime_X_sub_C inj hab).pow) fun v _ => ?_
      rw [expand_at (N v)]
      refine Finset.dvd_sum fun j _ => ?_
      by_cases low : (j : ℕ) < 2 * ρ
      · have vanish : (localMatrix K (N v) e).mulVec x j = 0 := by
          have val := congrFun zero (v, ⟨j, low⟩)
          simpa only [T, Matrix.mulVec, dotProduct, Matrix.map_apply, rows,
            dite_eq_left j.isLt, localMatrix, Pi.zero_apply] using val
        rw [vanish, map_zero, zero_mul]
        exact dvd_zero _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt low)) _
    have deg : Q.natDegree = e := by
      unfold Q
      rw [degree_halfModulus]
      simp [e]
      <;> ring
    have vanish : form x = 0 := by
      by_contra ne
      exact (not_lt_of_ge (deg.ge.trans (natDegree_le_of_dvd div ne)))
        ((natDegree_lt_iff_degree_lt ne).mpr (degree_form x))
    exact funext fun i => by rw [← coefficient_form x i, vanish, coeff_zero, Pi.zero_apply]
  intro x y eq
  exact sub_eq_zero.mp (ker (x - y) (by rw [Matrix.mulVec_sub, show T.mulVec x = T.mulVec y from eq, sub_self]))

theorem hermite_onto (M : ValuedSpace.{0} K) (N : Fin k → ℤ) (ρ : ℕ)
    (inj : Function.Injective (fun i => (N i : K))) :
    (⊤ : M.Sub (Fin (2 * (k * ρ)))).map ((rows N ρ (2 * (k * ρ))).map (Int.castRingHom K)) = ⊤ := by
  let T := (rows N ρ (2 * (k * ρ))).map (Int.castRingHom K)
  have onto : Function.Surjective T.mulVecLin := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (hermite_injective N ρ inj)
    simp
    ring
  obtain ⟨U, inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective T.mulVec from onto)
  exact Sub.map_top_of_rightInverse inv

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
