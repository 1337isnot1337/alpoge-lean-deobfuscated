import RationalAbc.LocalEstimate.SectionConstraints
import RationalAbc.IntegralMoment

/-!
# An integral matrix for all affine node conditions

Project 11, P.M24916:17–54 specialized to integer nodes and a
common radius ρ. At node n the change of basis has columns (X−n)^j.
The inverse matrix is integral because the determinant is one.

Store 2ρ rows for each node. Zero padding permits e < 2ρ. When e
is larger, the omitted coefficients have level at most −ρ, where
IntegralLevels makes the step full. With a common radius the
dependent index in P.M24916 becomes a product of finite types.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.SubmoduleModel Polynomial
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps GapFrame

variable {K : Type} [Field K] {k ρ e : ℕ} {M : ValuedSpace.{0} K}

/-- Column j expresses (X−n)^j in the ordinary monomial basis. -/
def origin (n : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  fun i j => ((X + C (-n)) ^ (j : ℕ)).coeff i

theorem origin_det (n : ℤ) (e : ℕ) : (origin n e).det = 1 := by
  have tri : (origin n e).IsUpperTriangular := by
    intro i j h
    change (j : ℕ) < i at h
    rw [origin, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
  rw [Matrix.det_of_isUpperTriangular tri]
  simp only [origin, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, Finset.prod_const_one]

theorem origin_cast (n : ℤ) (e : ℕ) :
    (origin n e).map (Int.castRingHom K) = changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e := by
  ext i j
  rw [Matrix.map_apply, origin, ← Polynomial.coeff_map]
  simp [changeMatrix, linearForm, nodeMatrix]

def localMatrix (K : Type) [Field K] (n : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) K :=
  ((origin n e)⁻¹).map (Int.castRingHom K)

theorem local_inverse (n : ℤ) (e : ℕ) :
    localMatrix K n e * changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e = 1 ∧
    changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e * localMatrix K n e = 1 := by
  have unit : IsUnit (origin n e).det := by rw [origin_det]; exact isUnit_one
  rw [← origin_cast, localMatrix, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.nonsing_inv_mul _ unit, Matrix.mul_nonsing_inv _ unit,
    Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨rfl, rfl⟩

/-- At (v,j), read the j-th coefficient in the basis at node v. -/
def rows (N : Fin k → ℤ) (ρ e : ℕ) : Matrix (Fin k × Fin (2 * ρ)) (Fin e) ℤ :=
  fun i a => if h : (i.2 : ℕ) < e then (origin (N i.1) e)⁻¹ ⟨i.2, h⟩ a else 0

theorem rows_apply (N : Fin k → ℤ) (ρ : ℕ) (x : Fin e → M.W) (v : Fin k) (j : Fin (2 * ρ)) :
    matrixAction M.W ((rows N ρ e).map (Int.castRingHom K)) x (v,j) =
      if h : (j : ℕ) < e then matrixAction M.W (localMatrix K (N v) e) x ⟨j, h⟩ else 0 := by
  by_cases h : (j : ℕ) < e <;> simp [matrixAction_apply, rows, localMatrix, h]

def cutBox (N : Fin k → ℤ) (ρ : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit)) :
    M.Sub (Fin k × Fin (2 * ρ)) :=
  ⨅ v : Fin k, ⨅ j : Fin (2 * ρ),
    ((z (N v : K)).step ((ρ : ℝ) - (j : ℕ))).comap2 (selectionMatrix K fun _ : Unit => (v,j))

theorem mem_cutBox (N : Fin k → ℤ) (ρ : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (x : Fin k × Fin (2 * ρ) → M.W) :
    x ∈ (cutBox N ρ z).1 ↔ ∀ (v : Fin k) (j : Fin (2 * ρ)), x (v,j) ∈ nodeLevels (fun i => (N i : K)) z v (ρ - (j : ℕ) : ℤ) := by
  simp only [cutBox, ← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf, Finset.mem_univ,
    forall_true_left, Sub.mem_comap2, matrixAction_selection_apply, nodeLevels,
    Int.cast_sub, Int.cast_natCast] <;> rfl

theorem constraints_eq (N : Fin k → ℤ) (ρ : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    {T : Finset (OnePoint K)}
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v)
    (levels : ∀ i, IntegralLevels (z (N i : K)) ρ) (e : ℕ) :
    constraints T id ρ ⊥ (fun v => (z v).step) e =
      (cutBox N ρ z).comap2 ((rows N ρ e).map (Int.castRingHom K)) := by
  refine Sub.ext2 fun x => ?_
  rw [constraint_test (b := fun i => (N i : K)) (z := z) cover, Sub.mem_comap2, mem_cutBox]
  constructor
  · intro h v j
    obtain ⟨u, mem, hx⟩ := h v
    rw [rows_apply]
    split_ifs with cut
    · rw [← hx, ← matrixAction_mul_apply, (local_inverse (K := K) (N v) e).1, matrixAction_one_apply]
      exact mem ⟨j, cut⟩
    · exact Submodule.zero_mem _
  · intro h v
    refine ⟨matrixAction M.W (localMatrix K (N v) e) x, ?_, ?_⟩
    · intro j
      by_cases active : (j : ℕ) < 2 * ρ
      · have h' := h v ⟨j, active⟩
        rw [rows_apply, dite_eq_left j.isLt] at h'
        exact h'
      · have low : (((ρ : ℤ) - (j : ℕ) : ℤ) : ℝ) ≤ -(ρ : ℝ) := by
          exact_mod_cast (show (ρ : ℤ) - (j : ℕ) ≤ -(ρ : ℤ) by omega)
        unfold nodeLevels
        rw [(levels v).bounded.low _ low]
        exact Sub.mem_top2 (M := M.toSubmoduleModel) (fun _ : Unit =>
          matrixAction M.W (localMatrix K (N v) e) x j)
    · rw [← matrixAction_mul_apply, (local_inverse (K := K) (N v) e).2, matrixAction_one_apply]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
