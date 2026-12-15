/- Reading edition
Shows that an invertible two-dimensional matrix whose characteristic polynomial has a root
and nonzero discriminant fixes exactly two projective points.
-/

module

public import Mathlib

@[expose] public section

namespace ArithmeticResults

open scoped LinearAlgebra.Projectivization Matrix

private lemma det_sub_scalar_fin_two {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K) :
    (G - Matrix.scalar (Fin 2) c).det = c ^ 2 - G.trace * c + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma exists_eigenvector_of_quadratic_root {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hc : c ^ 2 - G.trace * c + G.det = 0) : ∃ v ≠ 0, G *ᵥ v = c • v := by
  obtain ⟨v, hWitness, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((det_sub_scalar_fin_two G c).trans hc)
  refine ⟨v, hWitness, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using h

private lemma quadratic_eq_zero_of_eigenvector {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    {v : Fin 2 → K} (hWitness : v ≠ 0) (h : G *ᵥ v = c • v) : c ^ 2 - G.trace * c + G.det = 0 := by
  rw [← det_sub_scalar_fin_two]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hWitness, ?_⟩
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, h]

private lemma eigenvectors_proportional_of_disc_ne {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K)
    (hdisc : G.trace ^ 2 - 4 * G.det ≠ 0) (c : K) {u v : Fin 2 → K} (hu : u ≠ 0)
    (hEigenU : G *ᵥ u = c • u) (hEigenV : G *ᵥ v = c • v) : ∃ a : K, a • u = v := by
  have hu0 := congrFun hEigenU 0
  have hu1 := congrFun hEigenU 1
  have hv0 := congrFun hEigenV 0
  have hv1 := congrFun hEigenV 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1 hv0 hv1
  have hCross : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra hNonzero
    have hG00 : G 0 0 = c := by
      have : (G 0 0 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu0 - u 1 * hv0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hNonzero)
    have hG01 : G 0 1 = 0 := by
      have : G 0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv0 - v 0 * hu0
      exact (mul_eq_zero.1 this).resolve_right hNonzero
    have hG10 : G 1 0 = 0 := by
      have : G 1 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu1 - u 1 * hv1
      exact (mul_eq_zero.1 this).resolve_right hNonzero
    have hG11 : G 1 1 = c := by
      have : (G 1 1 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv1 - v 0 * hu1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hNonzero)
    apply hdisc
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, hG00, hG01, hG10, hG11]
    ring
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hCross
    · simp [h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -hCross

theorem ncard_fixed_points_eq_two_of_split {K : Type*} [Field K] (g : GL (Fin 2) K)
    (hRoot5 : ∃ z : K, z ^ 2 - Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) * z +
      (g : Matrix (Fin 2) (Fin 2) K).det = 0)
    (hdisc : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 -
      4 * (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0) :
    {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x}.ncard = 2 := by
  set G : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨z, hz⟩ := hRoot5
  have hz' : (G.trace - z) ^ 2 - G.trace * (G.trace - z) + G.det = 0 := by
    linear_combination hz
  have hNonzero : z ≠ G.trace - z := by
    intro h
    apply hdisc
    linear_combination (2 * z - G.trace) * h - 4 * hz
  have hfix (v : Fin 2 → K) (hWitness : v ≠ 0) :
      Matrix.GeneralLinearGroup.toLin g • Projectivization.mk K v hWitness = Projectivization.mk K v hWitness ↔
        ∃ c : K, G *ᵥ v = c • v := by
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact exists_congr fun c => eq_comm
  obtain ⟨u, hu, hEigenU⟩ := exists_eigenvector_of_quadratic_root G z hz
  obtain ⟨w, hw, hFixed⟩ := exists_eigenvector_of_quadratic_root G _ hz'
  have hFixedSetEq : {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x} =
      {Projectivization.mk K u hu, Projectivization.mk K w hw} := by
    ext x
    induction x using Projectivization.ind with
    | h v hWitness =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfix,
        Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨c, hc⟩
        have : (c - z) * (c - (G.trace - z)) = 0 := by
          linear_combination quadratic_eq_zero_of_eigenvector G c hWitness hc - hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inl (eigenvectors_proportional_of_disc_ne G hdisc z hu hEigenU hc)
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inr (eigenvectors_proportional_of_disc_ne G hdisc _ hw hFixed hc)
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨z, by rw [Matrix.mulVec_smul, hEigenU, smul_comm]⟩
        · exact ⟨_, by rw [Matrix.mulVec_smul, hFixed, smul_comm]⟩
  rw [hFixedSetEq, Set.ncard_pair]
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  apply hNonzero
  have h := hEigenU
  rw [Matrix.mulVec_smul, hFixed, smul_comm, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)).symm

end ArithmeticResults
