/- Reading edition
Relates vertex actions to permutation powers, factors Coxeter products by successive
colors and bounds positive return times under transitivity.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

open Equiv Equiv.Perm Function Finset ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

namespace ArithmeticCore.MilnorWood2.Monodromy.Braid.Invariant2.ColorPrefixActions

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem act_mul5 (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε w (g * h) = walkEndpoint ε (walkEndpoint ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem cocycle_mul2 (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε w (g * h) = exists_conjugating ε w g * exists_conjugating ε (walkEndpoint ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem act_one4 (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) : walkEndpoint ε w 1 = w := (hW d V ε w).2.1

theorem cocycle_one2 (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) : exists_conjugating ε w 1 = 1 := (hW d V ε w).2.2.1

theorem act_retract_eq_act2 (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε w (exists_conjugating ε w g) = walkEndpoint ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def endpointPerm (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) : Perm V where
  toFun w := walkEndpoint ε w g
  invFun w := walkEndpoint ε w g⁻¹
  left_inv w := by
    show walkEndpoint ε (walkEndpoint ε w g) g⁻¹ = w
    rw [← act_mul5 hW, mul_inv_cancel, act_one4 hW]
  right_inv w := by
    show walkEndpoint ε (walkEndpoint ε w g⁻¹) g = w
    rw [← act_mul5 hW, inv_mul_cancel, act_one4 hW]

theorem endpointPerm_apply (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (w : V) :
    endpointPerm hW ε g w = walkEndpoint ε w g := rfl

theorem actPerm_pow_apply (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (n : ℕ) (w : V) :
    (endpointPerm hW ε g ^ n) w = walkEndpoint ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [act_one4 hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, endpointPerm_apply, ← act_mul5 hW, ← pow_succ']

theorem actPerm_iterate_apply (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (n : ℕ)
    (w : V) : (endpointPerm hW ε g)^[n] w = walkEndpoint ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, actPerm_pow_apply]

theorem actPerm_zpow_apply (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (n : ℤ) (w : V) :
    (endpointPerm hW ε g ^ n) w = walkEndpoint ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, actPerm_pow_apply]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, actPerm_pow_apply, ← act_mul5 hW, inv_mul_cancel,
      act_one4 hW]

theorem retract_pow_of_act_eq_self (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (w : V)
    (h : walkEndpoint ε w g = w) (n : ℕ) : exists_conjugating ε w (g ^ n) = exists_conjugating ε w g ^ n := by
  induction n with
  | zero => simp [cocycle_one2 hW]
  | succ n ih =>
    have hd : walkEndpoint ε w (g ^ n) = w := by
      rw [← actPerm_pow_apply hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, cocycle_mul2 hW, ih, hd, pow_succ]

theorem coxeter_empty : subsetWord (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [subsetWord, wordProduct2]

theorem filter_color_lt_succ_eq_append {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have hColMin : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := hColMin b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem coxeter_color_lt_succ {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    subsetWord ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      subsetWord ({j | col j < t} : Finset (Fin (d + 2))) * subsetWord ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold subsetWord
  rw [filter_color_lt_succ_eq_append hcol t _ (List.pairwise_le_finRange _)]
  simp [wordProduct2]

theorem coxeter_color_lt_eq_univ {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    subsetWord ({j | col j < T} : Finset (Fin (d + 2))) = subsetWord univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem card_le_of_coxeter_return (hW : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : walkEndpoint ε u (subsetWord univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (endpointPerm hW ε (subsetWord univ)) n u := by
    show _ = _
    rw [actPerm_iterate_apply]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (endpointPerm hW ε (subsetWord univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, actPerm_iterate_apply, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem not_isPeriodic_of_not (hW : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε) {v : V}
    (hWitness : ¬IsPeriodic2 ε univ v) (w : V) : ¬IsPeriodic2 ε univ w := by
  rintro ⟨m, hm, hnSpec2⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.InvolutionGroup (d + 2) := subsetWord univ
  set τ := endpointPerm hW ε δ
  have hw : walkEndpoint ε (walkEndpoint ε v (δ ^ n)) (δ ^ m) = walkEndpoint ε v (δ ^ n) := by
    rw [← act_retract_eq_act2 hW, hnSpec2, act_one4 hW]
  have hv' : walkEndpoint ε v (δ ^ m) = v := by
    rw [← actPerm_pow_apply hW, ← actPerm_pow_apply hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← actPerm_pow_apply hW]
    exact (τ ^ n).injective hw
  have h1 : exists_conjugating ε v (δ ^ (n + m)) = exists_conjugating ε v (δ ^ n) := by
    rw [pow_add, cocycle_mul2 hW, hnSpec2, mul_one]
  have h2 : exists_conjugating ε v (δ ^ (n + m)) = exists_conjugating ε v (δ ^ m) * exists_conjugating ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, cocycle_mul2 hW, hv']
  have h3 : exists_conjugating ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact hWitness ⟨m, hm, h3⟩

theorem isPeriodic_walkEndpoint (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : IsPeriodic2 ε S w) : IsPeriodic2 ε S (walkEndpoint ε w (subsetWord S)) := by
  obtain ⟨n, hn, hnSpec2⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : walkEndpoint ε w (subsetWord S ^ n) = w := by rw [← act_retract_eq_act2 hW, hnSpec2, act_one4 hW]
  have h1 : exists_conjugating ε w (subsetWord S ^ (n + 1)) = exists_conjugating ε w (subsetWord S) := by
    rw [pow_succ, cocycle_mul2 hW, hnSpec2, hd, one_mul]
  have h2 : exists_conjugating ε w (subsetWord S ^ (n + 1)) = exists_conjugating ε w (subsetWord S) * exists_conjugating ε (walkEndpoint ε w (subsetWord S)) (subsetWord S ^ n) := by
    rw [pow_succ', cocycle_mul2 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end ArithmeticCore.MilnorWood2.Monodromy.Braid.Invariant2.ColorPrefixActions
