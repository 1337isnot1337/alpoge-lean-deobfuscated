/- Reading edition
Proves natural exponentiation is primitive recursive and uses this to show an auxiliary
constant function is primitive recursive and hence computable.
-/

module
public import P.Consequences.N.NorthcottCountBound

@[expose] public section

namespace ArithmeticResults

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_ninthAuxConst : Primrec₂ boundedHeightCount := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hSnd : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have hSucc : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := primrec_pow.comp (hc 3) hSnd
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := primrec_pow.comp (hc 2) hSucc
  have hNinePow : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    primrec_pow.comp (hc 9) (Primrec.nat_mul.comp hd hSnd)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 hNinePow) (hc 1)
  have hBase : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    primrec_pow.comp hbase hSucc
  have hFull : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd hBase)
  exact hFull

theorem computable_ninthAuxConst2 : BoundedHeightCountComputable :=
  primrec_ninthAuxConst.to_comp

end ArithmeticResults
