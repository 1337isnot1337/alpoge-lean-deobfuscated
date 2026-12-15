/- Reading edition
Shows anisotropic traceless matrices have no left eigenvectors and that eigenvectors of
the unipotent matrix [[1,1],[0,1]] over 𝔽ₚ lie on the first axis. These facts exclude a
normalizer-type Galois image.
-/

import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

namespace ArithmeticResults.EllipticTorsionTheory

open Matrix
open scoped MatrixGroups Classical

namespace NormalizerExclusion

variable {p : ℕ}

theorem mul_self_eq_neg_det_smul_one_of_trace_zero (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hIndexJ : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at hIndexJ
  have hd : J 1 1 = -J 0 0 := by linear_combination hIndexJ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem no_left_eigenvector_anisotropic [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [mul_self_eq_neg_det_smul_one_of_trace_zero J hIndexJ.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact hIndexJ.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem p_smul_torsion_eq_zero {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev firstBasisVector2 : Fin 2 → ZMod p := ![1, 0]

def unipotentGenerator : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem unipotent_fixes_first :
    ((unipotentGenerator : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (firstBasisVector2 : Fin 2 → ZMod p) = firstBasisVector2 := by
  ext i
  fin_cases i <;> simp [unipotentGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eigenvector_second_coord_zero [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((unipotentGenerator : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [unipotentGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem eq_smul_first_of_coord_zero [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • firstBasisVector2 := by
  ext i
  fin_cases i <;> simp [h]

end NormalizerExclusion

open NormalizerExclusion in
theorem normalizer_case_excluded : ArithmeticResults.EllipticTorsionTheory.NormalizerExclusion := by
  intro F _ _ W p hp hpCond hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, hJSpec⟩, hIndexJ, hcomm⟩ := hN
  obtain ⟨e', ⟨hBEmb, exists_preimage2⟩, hExistsSigma⟩ := hB
  obtain ⟨σ, hσ⟩ := hExistsSigma unipotentGenerator
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := hJSpec (e' firstBasisVector2) (p_smul_torsion_eq_zero (M := ArithmeticResults.GeometricPoints W) e' _)
  have hfix : ArithmeticResults.galoisAction W σ (e a) = e a := by
    rw [ha, hσ, unipotent_fixes_first]
  obtain ⟨w, hw⟩ := exists_preimage2 (e (a ᵥ* J)) (p_smul_torsion_eq_zero (M := ArithmeticResults.GeometricPoints W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := eigenvector_second_coord_zero hpCond w s (hBEmb hQ)
  rw [eq_smul_first_of_coord_zero w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := hBEmb (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply no_left_eigenvector_anisotropic hIndexJ ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end ArithmeticResults.EllipticTorsionTheory
