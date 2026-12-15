/- Reading edition
Shows that if g is weight two invariant under Γ0(pN), then g slashed by diag(1,p) is
invariant under any SL2(ℤ) matrix with upper-right entry divisible by p and lower-left by
N.
-/

module
public import P.Consequences.D.DiagonalScalingMatrix

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem slash_diag_invariant_of_entry_dvd {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (hDeltaLtP : (p : ℤ) ∣ δ 0 1)
    (hDeltaN : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] diagOneP p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] diagOneP p := by
  obtain ⟨b, hb⟩ := hDeltaLtP
  obtain ⟨c, hc⟩ := hDeltaN
  have hDetAux4 := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at hDetAux4
  obtain ⟨δ', hZeroAux, hPair2, hAux2, hEleven⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination hDetAux4⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, hAux2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have hMapEq2 : diagOneP p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * diagOneP p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_diagOneP, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, hZeroAux, hPair2, hAux2, hEleven,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hMapEq2, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end ArithmeticResults
