/- Reading edition
Shows line stabilizers are invariant under nonzero scaling and that each nonzero residue
vector mod p lifts to a primitive integer pair completing to a unimodular matrix with
controlled size.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open StatementData Matrix

namespace PrimitiveRepresentativeExists

theorem stabilizer_smul_eq {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    rowLineStabilizer (c • w) = rowLineStabilizer w := by
  ext a
  simp only [rowLineStabilizer, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end PrimitiveRepresentativeExists

open PrimitiveRepresentativeExists in
theorem primitive_representative_exists_holds : PrimitiveRepresentativeExists := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have hDvdLeft : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have hDvdRight : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := hDvdLeft
  obtain ⟨b, hb⟩ := hDvdRight
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have hBezout : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have hBase4 : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have hzSpec3 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ hzSpec3
    generalize Int.gcdA (ν 0) (ν 1) = A at hBezout ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at hBezout ⊢
    rw [ha, hb] at hBezout
    linear_combination -hBezout
  have thetaLevel : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [thetaLevel, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [thetaLevel, h0, smul_zero]
  · rw [thetaLevel, stabilizer_smul_eq _ hgp]

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
