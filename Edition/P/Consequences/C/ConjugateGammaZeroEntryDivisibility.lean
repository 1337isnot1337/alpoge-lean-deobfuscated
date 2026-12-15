/- Reading edition
Shows that conjugating an element of Γ0(pN) by β with N dividing its lower-left entry and
p dividing its lower-right entry gives a matrix with upper-right divisible by p and
lower-left divisible by N.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem conj_gamma0_entries_dvd {N p : ℕ} (β : SL(2, ℤ)) (hNDvdLower : (N : ℤ) ∣ β 1 0)
    (hpDvdCorner : (p : ℤ) ∣ β 1 1) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (p * N)) :
    (p : ℤ) ∣ (β⁻¹ * γ * β) 0 1 ∧ (N : ℤ) ∣ (β⁻¹ * γ * β) 1 0 := by
  rw [Gamma0_mem] at hγ
  have hγ' : ((p * N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hb : ((β 1 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpDvdCorner
  have hc : ((β 1 0 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hNDvdLower
  have hC10ModP : ((γ 1 0 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨N, by push_cast; ring⟩ hγ')
  have hC10ModN : ((γ 1 0 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨p, by push_cast; ring⟩ hγ')
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb, hC10ModP]
    ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc, hC10ModN]
    ring

end ArithmeticResults
