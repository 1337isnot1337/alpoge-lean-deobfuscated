/- Reading edition
Proves that for p ≡ 1 mod 3, a determinant-one matrix commuting or anticommuting with an
anisotropic traceless J and with cube equal to one is the identity, via explicit commutant
algebra.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults Matrix

private lemma exists_primitive_cube_root_mod_p {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have hCubeOne : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have huNeOne : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have hCubeFactor : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination hCubeOne
  rcases mul_eq_zero.1 hCubeFactor with h | h
  · exact absurd (sub_eq_zero.1 h) huNeOne
  · exact h

private lemma lower_entry_ne_zero_of_anisotropic {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) :
    J 1 0 ≠ 0 := by
  intro hc
  have hTraceZero16 : J 1 1 = -J 0 0 := by
    have := hIndexJ.1
    rw [trace_fin_two] at this
    linear_combination this
  apply hIndexJ.2 (J 0 0)
  rw [det_fin_two, hc, hTraceZero16]
  ring

private lemma commutant_eq_span_one_J {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := lower_entry_ne_zero_of_anisotropic hIndexJ
  have hTraceZero16 : J 1 1 = -J 0 0 := by
    have := hIndexJ.1
    rw [trace_fin_two] at this
    linear_combination this
  have hEntryTopLeft2 := congrFun (congrFun hcomm 0) 0
  have hEntryBottomLeft2 := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at hEntryTopLeft2 hEntryBottomLeft2
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination hEntryTopLeft2
  · linear_combination hEntryBottomLeft2

private lemma sq_eq_neg_det_smul_one {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hTraceZero16 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have hTraceRel3 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at hTraceZero16
    linear_combination hTraceZero16
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, hTraceRel3] <;> ring

private lemma det_scalar_add_smul {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hTraceZero16 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have hTraceRel3 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at hTraceZero16
    linear_combination hTraceZero16
  simp [det_fin_two, hTraceRel3]
  ring

private lemma cube_scalar_add_smul {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hTraceZero16 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have hTraceAux := sq_eq_neg_det_smul_one hTraceZero16
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, hTraceAux, mul_assoc]
  module

theorem eq_one_of_cube_eq_one_of_commutes : NormalizerOrderThreeTrivial := by
  intro p _ hp J g hIndexJ hDetLe hgHyp hCubeOne
  have hcomm : g * J = J * g := by
    rcases hgHyp with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, hCubeOne, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := commutant_eq_span_one_J hIndexJ hcomm
  rw [cube_scalar_add_smul hIndexJ.1] at hCubeOne
  rw [det_scalar_add_smul hIndexJ.1] at hDetLe
  have hc := lower_entry_ne_zero_of_anisotropic hIndexJ
  have hEntryTopLeft2 := congrFun (congrFun hCubeOne 0) 0
  have hEntryBottomLeft2 := congrFun (congrFun hCubeOne 1) 0
  simp at hEntryTopLeft2 hEntryBottomLeft2
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := hEntryBottomLeft2.resolve_right hc
  rw [hQ, zero_mul, add_zero] at hEntryTopLeft2
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * hDetLe + hEntryTopLeft2
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := exists_primitive_cube_root_mod_p hp
    apply hIndexJ.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end ArithmeticCore.ExtendedVars.HasNormalizerImage
