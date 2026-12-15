/- Reading edition
Uses increasing normal words and trace length identities to show that the total trace
length around a closed cycle equals twice its period minus two.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.N.NoInvolutionsInRetractedStabilizers

open Function

namespace ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.ClosedCycleLengths
open ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem walkTrace_sublist4 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (walkTrace ε v l).2.Sublist l
  | _, [] => by simp [walkTrace]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [walkTrace, h, ↓reduceIte]
      exact (walkTrace_sublist4 ε _ l).cons_cons i
    · simp only [walkTrace, h, ↓reduceIte]
      exact (walkTrace_sublist4 ε v l).cons i

private theorem normalFormWord_wordProd3 (hN : UniqueNormalization) (k : List (Fin d)) (hk : IsReducedWord k) : normalFormWord (wordProduct2 k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (wordProduct2 k)
  have hs : IsReducedWord (normalFormWord (wordProduct2 k)) ∧ wordProduct2 (normalFormWord (wordProduct2 k)) = wordProduct2 k :=
    Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = wordProduct2 k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem word_weight_of_strictly_increasing : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → wordWeight k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [wordWeight]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := word_weight_of_strictly_increasing (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [wordWeight, ih]
    simp only [exists_power_series_correction, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), exists_conjugating ε w (subsetWord S) = wordProduct2 k ∧
      normalFormWord (exists_conjugating ε w (subsetWord S)) = k ∧ (k ≠ [] → reducedWordWeight (exists_conjugating ε w (subsetWord S)) = k.length - 1) := by
  set indexList := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : subsetWord S = wordProduct2 indexList := rfl
  refine ⟨(walkTrace ε w indexList).2, ?_⟩
  have hEvalEq : exists_conjugating ε w (subsetWord S) = wordProduct2 (walkTrace ε w indexList).2 := by rw [hc]; exact ((hW d V ε w).1 indexList).2
  have hSorted : ((walkTrace ε w indexList).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (walkTrace_sublist4 ε w indexList)
  have hNodup : IsReducedWord (walkTrace ε w indexList).2 := hSorted.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨hEvalEq, by rw [hEvalEq, normalFormWord_wordProd3 hN _ hNodup], fun hArg => ?_⟩
  rw [hEvalEq, (hB (d + 2)).1 _ hNodup, word_weight_of_strictly_increasing _ hSorted hArg]

theorem sum_trace_length_closed_cycle (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hC : coxeterTraceLengthLaws)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (hWitness : IsPeriodic2 ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => walkEndpoint ε w (subsetWord S)) v),
        ((normalFormWord (exists_conjugating ε ((fun w => walkEndpoint ε w (subsetWord S))^[j] v) (subsetWord S))).length : ℤ) =
      2 * (minimalPeriod (fun w => walkEndpoint ε w (subsetWord S)) v : ℤ) - 2 := by
  classical
  set c := subsetWord S with hc
  set f : V → V := fun w => walkEndpoint ε w c with hf
  have W := hW d V ε
  have hSquareIter : ∀ j v, walkEndpoint ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((normalFormWord (exists_conjugating ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec hWitness
  set m := Nat.find hWitness with hmDef
  have hNotOne : ∀ j, 0 < j → j < m → exists_conjugating ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min hWitness hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : exists_conjugating ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, hPassWord, -⟩ := pass hN hB hW ε S v
      have hkNil : k = [] := by
        rw [← hPassWord, h1, show (1 : Order.InvolutionGroup (d + 2)) = wordProduct2 [] from rfl, normalFormWord_wordProd3 hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((normalFormWord (exists_conjugating ε v (subsetWord S))).length : ℤ) = 2 * 1 - 2
      rw [hPassWord, hkNil]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => hNotOne j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : exists_conjugating ε v (c ^ (n + 1)) * exists_conjugating ε u c = 1 := by
        rw [hu, ← hSquareIter, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : exists_conjugating ε v (c ^ (n + 1)) = (exists_conjugating ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, hPassWord, hw⟩ := pass hN hB hW ε S u
      have hkNe : k ≠ [] := by
        rintro rfl
        apply hNotOne (n + 1) (by omega) (by omega)
        rw [hinv]
        show (exists_conjugating ε u (subsetWord S))⁻¹ = 1
        rw [hk]
        simp [wordProduct2]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw hkNe] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((normalFormWord (exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ j)) (subsetWord S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, hSquareIter]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((normalFormWord (exists_conjugating ε u (subsetWord S))).length : ℤ) = k.length
        rw [hPassWord]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← hSquareIter, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with hpDef
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have hqPos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have hmEq : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with hqLt | hTwoLe7
  · have : q = 1 := by omega
    subst this
    rw [hmEq] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have hqTwoLe : (2 : ℤ) ≤ q := by exact_mod_cast hTwoLe7
    have hProdEq : (q : ℤ) * (2 * p - L) = 2 := by rw [hmEq] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have hqEqTwo : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst hqEqTwo
    set g := exists_conjugating ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := hNotOne p hp (by omega)
    have hFixed : walkEndpoint ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, hSquareIter]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, hSquareIter, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact RetractedStabilizers.mul_self_ne_one_of_retracted_loop hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) hFixed hg1 hgg

end ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.ClosedCycleLengths
