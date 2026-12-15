/- Reading edition
Proves that the three-variable threshold k + 4κ + C + 8 is primitive recursive and hence
computable on triples of natural numbers.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

private theorem power_sum_threshold_primrec :
    Primrec fun p : ℕ × ℕ × ℕ => equalPowerSumThreshold p.1 p.2.1 p.2.2 := by
  unfold equalPowerSumThreshold
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem power_sum_threshold_computable : ThresholdComputable :=
  power_sum_threshold_primrec.to_comp

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
