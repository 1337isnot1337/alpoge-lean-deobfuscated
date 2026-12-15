/- Reading edition
Combines the family criterion, the stabilizer line families and the affine line lower
bound with an arithmetic counting inequality to obtain many independent sums for line
stabilizers.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open StatementData Real Module Matrix Complex
open scoped Classical

namespace StabilizerIndependence

theorem line_invariant_smul_of_ne_zero2 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    rowLineStabilizer (c • w) = rowLineStabilizer w := by
  ext a
  change (∃ s : ZMod p, (c • w) ᵥ* a = s • (c • w)) ↔ ∃ s : ZMod p, w ᵥ* a = s • w
  simp only [Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun v => c⁻¹ • v) hs
    simpa [smul_smul, smul_comm s c, ← mul_assoc, inv_mul_cancel₀ hc] using h
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem cast_e1_eq_basisVec (p : ℕ) :
    (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : ZMod p)) = basisVecFirst p := by
  funext i
  fin_cases i <;> simp [basisVecFirst]

theorem stabilizer_count_inequality (q P d : ℝ) (hq : 2 ≤ q) (hP : 0 ≤ P) (hd : 5 * P ≤ d) :
    q ^ 4 * (180 * P) ^ 2 ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 := by
  have h5 : (5 * P) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hP2 : 0 ≤ q ^ 3 * P ^ 2 := by positivity
  have key : q ^ 3 * P ^ 2 * (32400 * q) ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP2
  calc q ^ 4 * (180 * P) ^ 2 = q ^ 3 * P ^ 2 * (32400 * q) := by ring
    _ ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) := key
    _ = 10 ^ 4 * (q - 1) * q ^ 3 * (5 * P) ^ 2 := by ring
    _ ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq3)

end StabilizerIndependence

open StabilizerIndependence in
theorem stabilizer_independence_holds : StabilizerIndependenceStep := by
  intro hC hF hD p _ Λ ν hp hΛ hν hLatticeNorm
  have hp3 : 3 ≤ p := le_trans (by norm_num) hp
  have hoff : ∀ t : ZMod p, basisVecFirst p ≠ t • ν := by
    intro t ht
    have hTNeZero : t ≠ 0 := by
      rintro rfl
      have h0 := congrFun ht 0
      simp [basisVecFirst] at h0
    have hμ := hLatticeNorm ![1, 0] (by
        rw [cast_e1_eq_basisVec]
        intro h
        have h0 := congrFun h 0
        simp [basisVecFirst] at h0)
      (by rw [cast_e1_eq_basisVec, ht, line_invariant_smul_of_ne_zero2 t hTNeZero])
    simp at hμ
    omega
  obtain ⟨S, x, hcard, h0, hAdd2, hmul, hdisj, hdiag⟩ := hF p ν hp3 hν hoff
  have hδ := hD p Λ ν hp hΛ hν hLatticeNorm
  refine hC p Λ (rowLineStabilizer ν) (ZMod p)ˣ S x (torsionSecondDerivativeSum Λ (affineLine (basisVecFirst p) ν)) hΛ h0 hAdd2 hmul
    hdisj (fun i => by rw [hdiag i]) ?_
  rw [hcard, ZMod.card_units]
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
  push_cast [Nat.cast_sub hp1]
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num) hp3
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have h5 : 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) ≤ ‖torsionSecondDerivativeSum Λ (affineLine (basisVecFirst p) ν)‖ := by
    rw [← mul_div_assoc]; exact hδ
  have := stabilizer_count_inequality (p : ℝ) _ _ hq hP h5
  rw [mul_div_assoc]
  linarith

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
