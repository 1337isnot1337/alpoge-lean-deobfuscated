/- Reading edition
Derives the tame-class dichotomy from four auxiliary assumptions, separating stable,
oscillating, and remaining classes. For a class predicate with an effective dichotomy,
it then gives computable interval checks for global and eventual nonnegativity of a
list recurrence. The name `hCount` is the counting input for the remaining classes.
-/

import P.Roth.C.ClassFormDecompositionProof
import P.Roth.P.PrimitiveRecursiveListRecurrences

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem tame_dichotomy_assembly_holds : TameDichotomyAssembly := by
  rintro hCount ⟨hIntVanish, hIntVanishComp, hThreshold⟩ ⟨hEventDiv, W, hEventDivComp, hW, hSignAux⟩ ⟨N', hN', hCubeStep2⟩
  have hN : Computable₂ fun k H => max (hIntVanish k H) (hEventDiv k H) := Primrec.nat_max.to_comp.comp₂ hIntVanishComp hEventDivComp
  refine ⟨fun k H => max (hIntVanish k H) (hEventDiv k H),
    fun k H => max (max (hIntVanish k H) (hEventDiv k H) + W k H) (N' (max (hIntVanish k H) (hEventDiv k H), k, H)), hN, ?_, ?_⟩
  · have hComputable7 : Computable₂ fun k H => N' (max (hIntVanish k H) (hEventDiv k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) hComputable7
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass2 β Q
  · exact Or.inl fun m hm => hThreshold k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases hOscillating : IsOscillatingClass2 β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, hMBound, hNeg⟩ :=
        hSignAux k H a u hu r hr s β Q hf hOscillating (max (hIntVanish k H) (hEventDiv k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans hMBound.le (le_max_left _ _), hNeg⟩
    · obtain ⟨m, hm1, -, hNeg⟩ := hSignAux k H a u hu r hr s β Q hf hOscillating (max M (hEventDiv k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, hNeg⟩
  obtain ⟨hCountFst, h7⟩ := hCount k H a u hu r hr s β Q hf hs hSt hOscillating
  have hD : dominantMultiplicitySum β Q = 6 ∧ ¬IsCriticalClass2 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h hOscillating
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, hMBound, hNeg⟩ :=
      hCubeStep2 (max (hIntVanish k H) (hEventDiv k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans hMBound (le_max_right _ _), hNeg⟩
  · obtain ⟨m, hm1, -, hNeg⟩ := hCubeStep2 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, hNeg⟩

theorem list_recurrence_sign_dichotomy {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWith2 P N N') {a init : List ℤ} (hl : ValidRecurrenceListInput a init)
    (hP : AllNonemptyClassesSatisfy P a.length (forwardListRecurrenceTerm a init)) {r : ℕ}
    (hr : r < skolemResiduePeriod a.length) :
    (∀ q, N a.length (recurrenceInputMaxAbs a init) ≤ q →
        0 ≤ forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r)) ∨
      ((∃ q, N a.length (recurrenceInputMaxAbs a init) ≤ q ∧ q ≤ N' a.length (recurrenceInputMaxAbs a init) ∧
          forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) < 0) := by
  have hu := list_recurrence_and_height_bounds a init hl
  obtain ⟨s, β, Q, hf, -⟩ := class_form_decomposition_exists _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [exponentialPolynomialValue]
    have hRecZero : forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem dichotomy_implies_decision_holds : DichotomyImpliesDecision := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => recurrenceInputMaxAbs p.1 p.2 :=
    primrec_height_of.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemResiduePeriod p.1.length :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hNComp : Computable fun p : List ℤ × List ℤ => N p.1.length (recurrenceInputMaxAbs p.1 p.2) :=
    hN.comp hk hH
  have hNPrimeComp : Computable fun p : List ℤ × List ℤ => N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have hCheckComputable : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => checkNonnegativeInterval p b.1 b.2 :=
    primrec_check_nonnegative_interval.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemResiduePeriod p.1.length * N p.1.length (recurrenceInputMaxAbs p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL hNComp
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemResiduePeriod p.1.length * (N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL hNPrimeComp
  have hmax : Computable fun p : List ℤ × List ℤ => skolemResiduePeriod p.1.length *
      max (N p.1.length (recurrenceInputMaxAbs p.1 p.2)) (N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp hNComp hNPrimeComp)
  constructor
  · refine ⟨_, hCheckComputable.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [check_nonnegative_interval_iff]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have hCases := fun r (hr : r < skolemResiduePeriod a.length) =>
      list_recurrence_sign_dichotomy hD hl hP hr
    set L := skolemResiduePeriod a.length
    set K := N a.length (recurrenceInputMaxAbs a init)
    set K' := N' a.length (recurrenceInputMaxAbs a init)
    have hLPos : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m hLPos
    have hLKLe : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have hLK1Le : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases hCases _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, hCheckComputable.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [check_nonnegative_interval_iff, Filter.eventually_atTop]
    have hCases := fun r (hr : r < skolemResiduePeriod a.length) =>
      list_recurrence_sign_dichotomy hD hl hP hr
    set L := skolemResiduePeriod a.length
    set K := N a.length (recurrenceInputMaxAbs a init)
    set K' := N' a.length (recurrenceInputMaxAbs a init)
    have hLPos : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m hmGe => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hLPos
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hLPos).2 (by rw [Nat.mul_comm]; exact hmGe)
      rcases hCases _ hr with h1 | ⟨⟨q, hKLeq, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L hKLeq
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, hEventuallyNonneg⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hLPos
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hLPos).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases hCases _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, hqLower, hqUpper⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q hLPos
        exact absurd hqUpper (not_lt.2 (hEventuallyNonneg _ (by omega)))

end ArithmeticCore.Roth2.Positivity2
