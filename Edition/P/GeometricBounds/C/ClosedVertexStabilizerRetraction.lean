/- Reading edition
Uses periodic Coxeter actions and sums over repeated periods to prove that stabilizing
words retract trivially at closed vertices when all edges are nondiagonal.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly
import P.GeometricBounds.C.CoxeterOrbitWordLengthSum
import P.GeometricBounds.C.ClosedCycleTraceLengthFormula

open Function

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

private lemma word_pow_eq_one_and_point_fixed (hW : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.InvolutionGroup (d + 2)) (h1 : exists_conjugating ε v x = 1) (hWitness : walkEndpoint ε v x = v) :
    ∀ n : ℕ, exists_conjugating ε v (x ^ n) = 1 ∧ walkEndpoint ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := word_pow_eq_one_and_point_fixed hW ε v x h1 hWitness n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, hWitness, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma retract_zpow_eq_one_of_act (hW : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.InvolutionGroup (d + 2)) (h1 : exists_conjugating ε v x = 1) (hWitness : walkEndpoint ε v x = v)
    (n : ℤ) : exists_conjugating ε v (x ^ n) = 1 ∧ walkEndpoint ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, hWitness] at hm
  have hd : walkEndpoint ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : exists_conjugating ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using word_pow_eq_one_and_point_fixed hW ε v x h1 hWitness n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact word_pow_eq_one_and_point_fixed hW ε v x⁻¹ hi hd (n + 1)

private lemma act_coxeter_pow_eq_iterate (hW : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, walkEndpoint ε v (subsetWord S ^ n) = (fun w => walkEndpoint ε w (subsetWord S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, act_coxeter_pow_eq_iterate hW ε S v n, iterate_succ_apply']

private lemma sum_range_mul_of_periodic {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, sum_range_mul_of_periodic ha k]
    simp only [hper]
    push_cast
    ring

private lemma minimal_period_pos_and_word_pow_eq_one (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hBC : coxeterTraceLengthLaws)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (hWitness : IsPeriodic2 ε S v) :
    0 < minimalPeriod (fun w => walkEndpoint ε w (subsetWord S)) v ∧
      exists_conjugating ε v (subsetWord S ^ minimalPeriod (fun w => walkEndpoint ε w (subsetWord S)) v) = 1 := by
  classical
  set f := fun w => walkEndpoint ε w (subsetWord S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ exists_conjugating ε v (subsetWord S ^ n) = 1 := hWitness
  set N := Nat.find hex
  obtain ⟨hNPos, hN1⟩ : 0 < N ∧ exists_conjugating ε v (subsetWord S ^ N) = 1 := Nat.find_spec hex
  have hNMin : ∀ j, 0 < j → j < N → exists_conjugating ε v (subsetWord S ^ j) ≠ 1 :=
    fun j hj hjLtN h => Nat.find_min hex hjLtN ⟨hj, h⟩
  have hsum := ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.OrbitLengthSum.orbit_cocycle_length_sum hN hB hW hBC ε S v N hNPos hN1 hNMin
  have hper := ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.ClosedCycleLengths.sum_trace_length_closed_cycle hN hB hW hBC ε hε S v hWitness
  have hIterateFixed : f^[N] v = v := by
    rw [← act_coxeter_pow_eq_iterate hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have hpDvdN : p ∣ N := IsPeriodicPt.minimalPeriod_dvd hIterateFixed
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, hNPos, hIterateFixed⟩
  obtain ⟨k, hk⟩ := hpDvdN
  have hPeriodic : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((normalFormWord (exists_conjugating ε (f^[j] v) (subsetWord S))).length : ℤ) with ha
  have hPeriodic7 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, hPeriodic.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, act_coxeter_pow_eq_iterate hW ε S v j]
    rfl
  rw [hk, sum_range_mul_of_periodic hPeriodic7 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have hkEqOne : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast hkEqOne]
  rw [← this]
  exact ⟨hNPos, hN1⟩

theorem retract_eq_one_of_closed_fixed : HolonomyStep := by
  intro hw d V _ _ ε S v hε hWitness g hg hgSpec
  have hW := hw.hNormal2
  have hL := fun z => hW d V ε z
  set f := fun w => walkEndpoint ε w (subsetWord S)
  set p := minimalPeriod f v
  have hoff : ¬NotInPowerOrbit ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 hWitness
  simp only [NotInPowerOrbit, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : walkEndpoint ε v (subsetWord S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, hgSpec]
  obtain ⟨hp0, hP⟩ := minimal_period_pos_and_word_pow_eq_one hw.normalForm hw.branch hW hw.leastData ε hε S v hWitness
  have hActPowEq : walkEndpoint ε v (subsetWord S ^ p) = v := by
    rw [act_coxeter_pow_eq_iterate hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨hRetractLeft, hRetractRight⟩ := retract_zpow_eq_one_of_act hW ε v _ hP hActPowEq (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : subsetWord S ^ n = (subsetWord S ^ p) ^ (n / p) * subsetWord S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (subsetWord S) p, ← zpow_mul, ← zpow_natCast (subsetWord S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((subsetWord S ^ p) ^ (n / p))).1 (subsetWord S ^ r)
  rw [← hsplit, hRetractRight, hRetractLeft, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← act_coxeter_pow_eq_iterate hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
