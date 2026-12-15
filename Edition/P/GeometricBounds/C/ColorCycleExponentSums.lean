/- Reading edition
Expresses retractions of color class products as powers of the full product, sums
exponents over permutation cycles, and shows a unique open cycle carries total exponent
equal to the vertex count.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.C.CoxeterOrbitWordLengthSum
import P.GeometricBounds.P.PermutationCycleMergingAndSums
import P.GeometricBounds.C.CoxeterActionsAndColorPrefixes

open Equiv Equiv.Perm Function Finset ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy.Braid.Invariant2.ColorPrefixActions

namespace ArithmeticCore.MilnorWood2.Monodromy



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma coxeter_empty_color {col : Fin (d + 2) → ℕ} :
    subsetWord ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, coxeter_empty]

omit [Fintype V] in
private lemma exists_zpow_of_not_adapted {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬NotInPowerOrbit ε univ v (subsetWord univ ^ n * subsetWord ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, exists_conjugating ε v (subsetWord univ ^ n * subsetWord ({j | col j < t} : Finset (Fin (d + 2)))) =
      exists_conjugating ε v (subsetWord univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [coxeter_empty_color, mul_one, zpow_natCast]
  · have h := hno n s
    unfold NotInPowerOrbit at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma exists_colorClass_lift_eq_zpow (hW : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬NotInPowerOrbit ε univ v (subsetWord univ ^ n * subsetWord ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, exists_conjugating ε w (subsetWord ({j | col j = t} : Finset (Fin (d + 2)))) =
      exists_conjugating ε w (subsetWord univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (walkEndpoint ε w (subsetWord ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := exists_zpow_of_not_adapted hno n t
  obtain ⟨m₁, h₁⟩ := exists_zpow_of_not_adapted hno n (t + 1)
  have hw : walkEndpoint ε v (subsetWord univ ^ n * subsetWord ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [act_mul5 hW, hn, ← act_mul5 hW, inv_mul_cancel, act_one4 hW]
  have hw₀ : walkEndpoint ε v (subsetWord univ ^ m₀) = w := by
    rw [← act_retract_eq_act2 hW, ← h₀, act_retract_eq_act2 hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [coxeter_color_lt_succ hcol, ← mul_assoc, cocycle_mul2 hW, h₀, hw] at e1
  have e2 : exists_conjugating ε v (subsetWord univ ^ m₁) =
      exists_conjugating ε v (subsetWord univ ^ m₀) * exists_conjugating ε w (subsetWord univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← cocycle_mul2 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma sum_color_exponents_eq_card (hW : wordActionLaws) (hC : OrbitWeightDichotomy) {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε)
    {v : V} (hWitness : ¬IsPeriodic2 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, exists_conjugating ε w (subsetWord ({j | col j = t} : Finset (Fin (d + 2)))) = exists_conjugating ε w (subsetWord univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => exists_conjugating ε w (subsetWord univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (not_isPeriodic_of_not hW hr hWitness w)).1
  have hColWirtinger : ∀ w t, exists_conjugating ε w (subsetWord ({j | col j < t} : Finset (Fin (d + 2)))) =
      exists_conjugating ε w (subsetWord univ ^ ∑ s ∈ range t, M (walkEndpoint ε w (subsetWord ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [coxeter_empty_color, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : walkEndpoint ε w (subsetWord univ ^ ∑ s ∈ range t,
          M (walkEndpoint ε w (subsetWord ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          walkEndpoint ε w (subsetWord ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← act_retract_eq_act2 hW, ← ih, act_retract_eq_act2 hW]
      rw [coxeter_color_lt_succ hcol, cocycle_mul2 hW, ih, hM, sum_range_succ, zpow_add,
        cocycle_mul2 hW _ w (subsetWord univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (walkEndpoint ε w (subsetWord ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← hColWirtinger, coxeter_color_lt_eq_univ hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (walkEndpoint ε w (subsetWord ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (endpointPerm hW ε (subsetWord ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (walkEndpoint ε w (subsetWord ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma retract_pow_eq_exponent_sum (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_conjugating ε w (subsetWord S) = exists_conjugating ε w (subsetWord univ ^ M w)) (w : V) (n : ℕ) :
    exists_conjugating ε w (subsetWord S ^ n) = exists_conjugating ε w (subsetWord univ ^
      ∑ j ∈ range n, M ((endpointPerm hW ε (subsetWord S))^[j] w)) := by
  induction n with
  | zero => simp [cocycle_one2 hW]
  | succ n ih =>
    have hx : walkEndpoint ε w (subsetWord univ ^ ∑ j ∈ range n, M ((endpointPerm hW ε (subsetWord S))^[j] w)) =
        (endpointPerm hW ε (subsetWord S))^[n] w := by
      rw [← act_retract_eq_act2 hW ε w (subsetWord univ ^ _), ← ih, act_retract_eq_act2 hW, actPerm_iterate_apply hW]
    rw [pow_succ, cocycle_mul2 hW, ih, ← actPerm_iterate_apply hW ε (subsetWord S) n w, hM, Finset.sum_range_succ,
      zpow_add, cocycle_mul2 hW, hx]

private lemma retract_period_eq_exponent_sum (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_conjugating ε w (subsetWord S) = exists_conjugating ε w (subsetWord univ ^ M w)) (w : V) :
    exists_conjugating ε w (subsetWord S ^ minimalPeriod (endpointPerm hW ε (subsetWord S)) w) = exists_conjugating ε w (subsetWord univ ^
      ∑ j ∈ range (minimalPeriod (endpointPerm hW ε (subsetWord S)) w), M ((endpointPerm hW ε (subsetWord S))^[j] w)) :=
  retract_pow_eq_exponent_sum hW ε S M hM w _

omit [DecidableEq V] in
private lemma minimalPeriod_pos2 (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma act_pow_minimalPeriod (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : walkEndpoint ε w (subsetWord S ^ minimalPeriod (endpointPerm hW ε (subsetWord S)) w) = w := by
  rw [← actPerm_iterate_apply hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma cycle_sum_zero_iff_closed (hW : wordActionLaws) (hC : OrbitWeightDichotomy) {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε)
    {v : V} (hWitness : ¬IsPeriodic2 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_conjugating ε w (subsetWord S) = exists_conjugating ε w (subsetWord univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (endpointPerm hW ε (subsetWord S)) w), M ((endpointPerm hW ε (subsetWord S))^[j] w) = 0 ↔
      IsPeriodic2 ε S w := by
  set ℓ := minimalPeriod (endpointPerm hW ε (subsetWord S)) w
  set s := ∑ j ∈ range ℓ, M ((endpointPerm hW ε (subsetWord S))^[j] w)
  have hℓ : 0 < ℓ := minimalPeriod_pos2 _ w
  have hRetract := act_pow_minimalPeriod hW ε S w
  have hγ : exists_conjugating ε w (subsetWord S ^ ℓ) = exists_conjugating ε w (subsetWord univ ^ s) := retract_period_eq_exponent_sum hW ε S M hM w
  have hds : walkEndpoint ε w (subsetWord univ ^ s) = w := by
    rw [← act_retract_eq_act2 hW ε w (subsetWord univ ^ s), ← hγ, act_retract_eq_act2 hW, hRetract]
  have hinj := ((hC d V ε univ w).1 (not_isPeriodic_of_not hW hr hWitness w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, cocycle_one2 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : walkEndpoint ε w (subsetWord S ^ n) = w := by rw [← act_retract_eq_act2 hW, h1, act_one4 hW]
    have e1 : exists_conjugating ε w (subsetWord S ^ (ℓ * n)) = (exists_conjugating ε w (subsetWord univ ^ s)) ^ n := by
      rw [pow_mul, retract_pow_of_act_eq_self hW ε _ w hRetract, hγ]
    have e2 : exists_conjugating ε w (subsetWord S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, retract_pow_of_act_eq_self hW ε _ w hdn, h1, one_pow]
    have hPowZpow : (exists_conjugating ε w (subsetWord univ ^ s)) ^ n = exists_conjugating ε w (subsetWord univ ^ (s * (n : ℤ))) := by
      rw [← retract_pow_of_act_eq_self hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : exists_conjugating ε w (subsetWord univ ^ (s * (n : ℤ))) = exists_conjugating ε w (subsetWord univ ^ (0 : ℤ)) := by
      rw [← hPowZpow, ← e1, e2, zpow_zero, cocycle_one2 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma cycle_sum_zero_or_ge_card (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hC : OrbitWeightDichotomy) {ε : Fin (d + 2) → Sym2 V}
    (hr : isTransitiveLoopless ε) {v : V} (hWitness : ¬IsPeriodic2 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_conjugating ε w (subsetWord S) = exists_conjugating ε w (subsetWord univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (endpointPerm hW ε (subsetWord S)) w), M ((endpointPerm hW ε (subsetWord S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (endpointPerm hW ε (subsetWord S)) w),
        M ((endpointPerm hW ε (subsetWord S))^[j] w) := by
  have hiff := cycle_sum_zero_iff_closed hW hC hr hWitness S M hM w
  set ℓ := minimalPeriod (endpointPerm hW ε (subsetWord S)) w
  set s := ∑ j ∈ range ℓ, M ((endpointPerm hW ε (subsetWord S))^[j] w)
  have hℓ : 0 < ℓ := minimalPeriod_pos2 _ w
  have hRetract := act_pow_minimalPeriod hW ε S w
  have hγ : exists_conjugating ε w (subsetWord S ^ ℓ) = exists_conjugating ε w (subsetWord univ ^ s) := retract_period_eq_exponent_sum hW ε S M hM w
  have hds : walkEndpoint ε w (subsetWord univ ^ s) = w := by
    rw [← act_retract_eq_act2 hW ε w (subsetWord univ ^ s), ← hγ, act_retract_eq_act2 hW, hRetract]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬IsPeriodic2 ε S w := fun h => hs.ne (hiff.2 h)
    set γ := exists_conjugating ε w (subsetWord univ ^ s) with hGammaDef2
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : exists_conjugating ε w (subsetWord S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : exists_conjugating ε w (subsetWord S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, retract_pow_of_act_eq_self hW ε _ w hRetract, hγ]
    have hU := ((hC d V ε univ w).1 (not_isPeriodic_of_not hW hr hWitness w)).2 (2 * s) s (by omega) (Or.inr hs)
    have hTwoSEq : exists_conjugating ε w (subsetWord univ ^ (2 * s)) = γ ^ 2 := by
      have : (subsetWord univ ^ (2 * s) : Order.InvolutionGroup (d + 2)) = (subsetWord univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, retract_pow_of_act_eq_self hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [hTwoSEq, ← hGammaDef2] at hU
    unfold weightDefect at hS2 hU
    have hInvMulSq : γ⁻¹ * γ ^ 2 = γ := by group
    have hSqInvMul : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [hInvMulSq] at hS2
    rw [hSqInvMul, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast card_le_of_coxeter_return hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma sameCycle_iff_iterate_lt (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (minimalPeriod_pos2 τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sum_eq_sum_over_cycles (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hFilterEq : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (sameCycle_iff_iterate_lt τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun hWitness => hWitness.symm, fun hWitness => hWitness.symm⟩
  rw [hFilterEq, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma exists_unique_open_cycle (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hC : OrbitWeightDichotomy) {ε : Fin (d + 2) → Sym2 V}
    (hr : isTransitiveLoopless ε) {v : V} (hWitness : ¬IsPeriodic2 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, exists_conjugating ε w (subsetWord ({j | col j = t} : Finset (Fin (d + 2)))) = exists_conjugating ε w (subsetWord univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (endpointPerm hW ε (subsetWord ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((endpointPerm hW ε (subsetWord ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬IsPeriodic2 ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (endpointPerm hW ε (subsetWord ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => endpointPerm hW ε (subsetWord ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set cycleSum : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ cycleSum t w := fun t w => by
    rcases cycle_sum_zero_or_ge_card hB hW hC hr hWitness _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have hCycleSumGe : ∀ t w, cycleSum t w ≠ 0 → (Fintype.card V : ℤ) ≤ cycleSum t w := fun t w h0 =>
    (cycle_sum_zero_or_ge_card hB hW hC hr hWitness _ (M · t) (hM · t) w).resolve_left h0
  have hCycleSumZeroIff : ∀ t w, cycleSum t w = 0 ↔ IsPeriodic2 ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    cycle_sum_zero_iff_closed hW hC hr hWitness _ (M · t) (hM · t) w
  have hsum := sum_color_exponents_eq_card hW hC hr hWitness hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), cycleSum t q.out := fun t =>
    sum_eq_sum_over_cycles (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), cycleSum t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), cycleSum t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have hSumEraseNonneg := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have hCycleSumNonneg := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have hTermNonneg := hCycleSumGe t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), cycleSum t q.out = 0 := by linarith
  have hRestSumZero : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, cycleSum t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), IsPeriodic2 ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → IsPeriodic2 ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isPeriodic_walkEndpoint hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have hNonzero : cycleSum t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((hCycleSumZeroIff t _).1 h0))
  have hTEq : t = t₀ := by
    by_contra hTEq
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨hTEq, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact hNonzero ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst hTEq
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact hNonzero ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 hRestSumZero _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma cycle_sum_shift_invariant (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (minimalPeriod_pos2 τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos2 τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma card_add_count_eq (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hBC : coxeterTraceLengthLaws)
    {ε : Fin (d + 2) → Sym2 V} (hr : isTransitiveLoopless ε) {v : V} (hWitness : ¬IsPeriodic2 ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (hWirtingerEq : exists_conjugating ε u₀ (subsetWord S ^ minimalPeriod (endpointPerm hW ε (subsetWord S)) u₀) =
      exists_conjugating ε u₀ (subsetWord univ ^ Fintype.card V))
    (hnc : ¬IsPeriodic2 ε S u₀)
    (hClosedOutside : ∀ w, ¬SameCycle (endpointPerm hW ε (subsetWord S)) u₀ w →
      exists_conjugating ε w (subsetWord S ^ minimalPeriod (endpointPerm hW ε (subsetWord S)) w) = 1) :
    S.card + coxeterCycleCount ε S = d + 3 := by
  classical
  set τ := endpointPerm hW ε (subsetWord S) with hτ
  set σ := endpointPerm hW ε (subsetWord (univ : Finset (Fin (d + 2)))) with hσ
  set wordLenS : V → ℤ := fun w => ((normalFormWord (exists_conjugating ε w (subsetWord S))).length : ℤ) with hSPow
  set wordLenUniv : V → ℤ := fun w => ((normalFormWord (exists_conjugating ε w (subsetWord (univ : Finset (Fin (d + 2)))))).length : ℤ) with hkMem2
  have hNonzero : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have hSumLenS : ∑ w, wordLenS w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => hNonzero i
    rw [hf] at h
    simp only [hSPow]
    exact_mod_cast h
  have hSumLenUniv : ∑ w, wordLenUniv w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact hNonzero i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [hkMem2]
    exact_mod_cast h
  have hPeriodPos : 0 < minimalPeriod τ u₀ := minimalPeriod_pos2 τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have hBCS := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hNotClosed := not_isPeriodic_of_not hW hr hWitness u₀
  have hBCUniv := (hBC d V ε univ).1 u₀ m (fun j hj h1 => hNotClosed ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, hWirtingerEq, hm] at hBCS
  rw [hBCS] at hBCUniv
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply card_le_of_coxeter_return hW hr u₀ _ (minimalPeriod_pos2 σ u₀)
    rw [← actPerm_iterate_apply hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have hOrbitUniv : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), wordLenUniv (walkEndpoint ε u₀ (subsetWord univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← hSumLenUniv, ← hOrbitUniv, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [actPerm_iterate_apply hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), wordLenS (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), wordLenS (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((normalFormWord (exists_conjugating ε (walkEndpoint ε u₀ (subsetWord S ^ j)) (subsetWord S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hSPow, hτ, actPerm_iterate_apply hW]
    rw [e, hn, hm]
    rw [hn] at hBCUniv
    simp only [hkMem2] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), wordLenS (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have hNoEarlyReturn : ∀ j, 0 < j → j < minimalPeriod τ w → exists_conjugating ε w (subsetWord S ^ j) ≠ 1 := by
      intro j hj hjLt h
      have hd : τ^[j] w = w := by
        rw [hτ, actPerm_iterate_apply hW, ← act_retract_eq_act2 hW, h, act_one4 hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.OrbitLengthSum.orbit_cocycle_length_sum hN hB hW hBC ε S w
      (minimalPeriod τ w) (minimalPeriod_pos2 τ w) (hClosedOutside w hw) hNoEarlyReturn
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hSPow, hτ, actPerm_iterate_apply hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => wordLenS w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, cycle_sum_shift_invariant]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have hIndicatorSum : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [hIndicatorSum, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have hShiftResult := ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.PermutationCycles.sum_eq_mul_cycleCount τ f (-2) hfc
  have hcc : coxeterCycleCount ε S = ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.PermutationCycles.cycleCount τ :=
    ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.PermutationCycles.card_step_quot_eq_cycleCount τ
  simp only [hf, Finset.sum_sub_distrib, hSumLenS, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at hShiftResult
  rw [hcc]
  have : (S.card : ℤ) + (ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.PermutationCycles.cycleCount τ : ℤ) = d + 3 := by
    rw [hc] at hShiftResult
    linarith
  exact_mod_cast this

private lemma act_closure_eq_coxeter_pow (hW : wordActionLaws) (hC : OrbitWeightDichotomy) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (hClosedOutside : ∀ w, ¬SameCycle (endpointPerm hW ε (subsetWord S)) u₀ w → IsPeriodic2 ε S w) (w : V)
    (g : Order.InvolutionGroup (d + 2)) (hg : g ∈ sub2 S) : ∃ n : ℕ, walkEndpoint ε w g = walkEndpoint ε w (subsetWord S ^ n) := by
  have hA : ∀ x, IsPeriodic2 ε S x → ∀ h ∈ sub2 S, SameCycle (endpointPerm hW ε (subsetWord S)) x (walkEndpoint ε x h) := by
    intro x hx h hh
    have hNotAdapted : ¬NotInPowerOrbit ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [NotInPowerOrbit, not_forall, not_not] at hNotAdapted
    obtain ⟨n, hn⟩ := hNotAdapted
    refine ⟨n, ?_⟩
    rw [actPerm_zpow_apply, ← act_retract_eq_act2 hW ε x h, hn, act_retract_eq_act2 hW]
  have hSameCycle : SameCycle (endpointPerm hW ε (subsetWord S)) w (walkEndpoint ε w g) := by
    by_cases hw : IsPeriodic2 ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (endpointPerm hW ε (subsetWord S)) u₀ w := by
      by_contra h
      exact hw (hClosedOutside w h)
    by_cases hx : IsPeriodic2 ε S (walkEndpoint ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← act_mul5 hW, mul_inv_cancel, act_one4 hW] at h
      exact h.symm
    · have hx' : SameCycle (endpointPerm hW ε (subsetWord S)) u₀ (walkEndpoint ε w g) := by
        by_contra h
        exact hx (hClosedOutside _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := hSameCycle.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, actPerm_pow_apply]⟩

end Core

theorem colored_coxeter_classification : traceLengthsImpliesColorDichotomy := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol hWitness
  classical
  by_cases hoff : ∃ n t : ℕ, NotInPowerOrbit ε univ v (subsetWord univ ^ n * subsetWord ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using exists_colorClass_lift_eq_zpow hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with hTDef
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, hWirtingerEq, huniq⟩ := exists_unique_open_cycle hB hW hC hr hWitness hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with hBDef
  have hBEq : ∀ w, exists_conjugating ε w (subsetWord B) = exists_conjugating ε w (subsetWord univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have hCardNe : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬IsPeriodic2 ε B u₀ := by
    rw [← cycle_sum_zero_iff_closed hW hC hr hWitness B (M · t₀) hBEq u₀, hWirtingerEq]
    exact_mod_cast hCardNe
  have hClosedOutside : ∀ w, ¬SameCycle (endpointPerm hW ε (subsetWord B)) u₀ w → IsPeriodic2 ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [hBDef, h j]
    have : IsPeriodic2 ε B u₀ := ⟨1, one_pos, by rw [hB0, coxeter_empty, one_pow, cocycle_one2 hW]⟩
    exact hnc this
  have hColEq : colorClass col i = B := by
    ext j
    simp [colorClass, hBDef, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : colorClass col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [hColEq]
    refine card_add_count_eq hN hB hW hBC hr hWitness B u₀ ?_ hnc ?_
    · rw [retract_period_eq_exponent_sum hW ε B (M · t₀) hBEq u₀, hWirtingerEq, zpow_natCast]
    · intro w hw
      have h0 := (cycle_sum_zero_iff_closed hW hC hr hWitness B (M · t₀) hBEq w).2 (hClosedOutside w hw)
      rw [retract_period_eq_exponent_sum hW ε B (M · t₀) hBEq w, h0, zpow_zero, cocycle_one2 hW]
  · rw [hColEq]
    exact act_closure_eq_coxeter_pow hW hC ε B u₀ hClosedOutside

end ArithmeticCore.MilnorWood2.Monodromy
