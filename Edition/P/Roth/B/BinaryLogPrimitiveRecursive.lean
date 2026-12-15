/- Reading edition
Proves a recursion for the base two logarithm of a successor and uses it to show the base
two logarithm is primitive recursive and hence computable.
-/

module
public import P.Roth.B.BinaryFormGrowthBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem nat_log_two_succ (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem primrec_log_two : Primrec (Nat.log 2) := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hPowPrimrec.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih => rw [nat_log_two_succ, ← ih]

theorem computable_log_two2 : Computable (Nat.log 2) :=
  primrec_log_two.to_comp

end ArithmeticCore.Roth2
