/- Reading edition
Uses primitive recursion for powers, factorials and bounded sums to prove computability of
the combined gap constant from a computable input function.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

private theorem primrec_pow_of_iterate : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem primrec_factorial4 : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_sum_range2 {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrec_gap_moment_factor : Primrec gapMomentFactor := by
  have hPrimrec : Primrec gapMomentPowerBase :=
    Primrec.nat_add.comp (primrec_pow_of_iterate.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow_of_iterate.comp hPrimrec Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (primrec_pow_of_iterate.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem primrec_gap_cutoff : Primrec₂ gapCutoff := by
  have hPrimrecAddTwo : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (primrec_pow_of_iterate.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_gap_moment_factor.comp hPrimrecAddTwo)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem primrec_gap_error_term : Primrec₂ gapErrorTerm := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => primrec_pow_of_iterate.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (primrec_factorial4.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem primrec_gap_error_sum : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (gapCutoff a j + 1),
      gapErrorTerm g (2 * (j + 1) * gapCutoff a j ^ (a + 1)) := by
  have hPrimrecComp : Primrec fun q : (ℕ × ℕ) × ℕ => gapCutoff q.1.1 q.1.2 :=
    primrec_gap_cutoff.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      gapErrorTerm g (2 * (p.2 + 1) * gapCutoff p.1 p.2 ^ (p.1 + 1)) :=
    primrec_gap_error_term.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (primrec_pow_of_iterate.comp hPrimrecComp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (primrec_sum_range2 hf).comp Primrec.id
    (Primrec.nat_add.comp (primrec_gap_cutoff.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem computable_gap_base_constant {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (gapBaseConstant c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (primrec_pow_of_iterate.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (primrec_pow_of_iterate.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem computable_gap_moment_constant : momentModulusComputable := by
  intro c hc
  have hComputable : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * gapBaseConstant c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (primrec_pow_of_iterate.to_comp.comp
        ((computable_gap_base_constant hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp hComputable primrec_gap_error_sum.to_comp).to₂

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
