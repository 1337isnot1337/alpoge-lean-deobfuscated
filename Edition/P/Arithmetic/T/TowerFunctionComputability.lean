/- Reading edition
Shows the tower function equals iterating y ↦ 2^y, then uses primitive recursiveness of
iteration and exponentiation to prove the tower function is computable in both arguments.
-/

module
public import P.Arithmetic.T.TowerComputabilityStatement

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

private theorem primrec_nat_pow5 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem tower_eq_iterate_two_pow (m n : ℕ) : StatementData.expTower m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem tower_computable : TowerComputable := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_nat_pow5.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ StatementData.expTower := h.of_eq fun p => (tower_eq_iterate_two_pow p.1 p.2).symm
  exact h₂.to_comp

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
