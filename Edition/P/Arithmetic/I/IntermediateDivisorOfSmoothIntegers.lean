/- Reading edition
Shows that an integer exceeding Y with all prime factors at most Z has a divisor strictly
above Y and at most YZ.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2

theorem intermediate_smooth_divisor : IntermediateSmoothDivisor := by
  intro d Y Z hY hYLt hPrimesLe
  have hdNe : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, hYLt⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, hYLtE⟩ := Nat.find_spec hex
  rw [← he] at hed hYLtE
  refine ⟨e, hed, hYLtE, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have hpLe : p ≤ Z :=
    hPrimesLe p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, hdNe⟩)
  have hDivDvd : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have hDivLt : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have hDivLe : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ hDivLt) ⟨hDivDvd, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul hDivLe hpLe

end ArithmeticCore.PolynomialValues2
