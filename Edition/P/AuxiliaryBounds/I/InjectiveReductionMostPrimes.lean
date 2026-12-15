/- Reading edition
Shows that reduction modulo P is injective on a finite set of bounded integers for most
weighted primes. The exceptional weight is bounded by (|N|+1)² log(2H)/Λ, using divisor
logarithm estimates.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem sum_bi_union_le_sum_of_nonneg2 {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem sum_log_prime_divisors_le_log (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have hProdPrimesDvd : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hProdPrimesDvd
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by
    exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem most_primes_injOn_reduction (ω : PrimeWeights2) {N : Finset ℤ} {s : ℤ} {Hn : ℝ} (hOneLeHn9 : 1 ≤ Hn)
    (hN : ∀ v ∈ N, |(v : ℝ)| ≤ Hn) (hs : s ∉ N) (hsAbsLe : |(s : ℝ)| ≤ Hn) :
    ω.ForMostGoodPrimes (((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ) fun P =>
      Set.InjOn (fun v : ℤ => (v : ZMod (P : ℕ))) (insert s N : Finset ℤ) := by
  classical
  set M : Finset ℤ := insert s N with hM
  have hMb : ∀ v ∈ M, |(v : ℝ)| ≤ Hn := by
    intro v hvMem
    rw [hM, Finset.mem_insert] at hvMem
    rcases hvMem with rfl | hvMem
    exacts [hsAbsLe, hN v hvMem]
  have hCardM : (M.card : ℝ) = N.card + 1 := by
    rw [hM, Finset.card_insert_of_notMem hs]
    push_cast
    ring
  let badLocus : ℤ × ℤ → Finset Nat.Primes := fun p => ω.S.filter fun P => (P : ℕ) ∣ (p.1 - p.2).natAbs
  have hBadWeightBound : ∀ p ∈ M.offDiag, ∑ P ∈ badLocus p, ω.w P ≤ Real.log (2 * Hn) / ω.Λ := by
    intro p hp
    obtain ⟨h1, h2, hNonzero⟩ := Finset.mem_offDiag.1 hp
    have hm : (p.1 - p.2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.2 hNonzero
    have hDiffAbsBound : (((p.1 - p.2).natAbs : ℕ) : ℝ) ≤ 2 * Hn := by
      rw [Nat.cast_natAbs]
      push_cast
      have := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      have := hMb _ h1
      have := hMb _ h2
      linarith
    have hBadProdDvd := sum_log_prime_divisors_le_log (badLocus p) hm fun P hP => (Finset.mem_filter.1 hP).2
    calc ∑ P ∈ badLocus p, ω.w P ≤ ∑ P ∈ badLocus p, Real.log (P : ℕ) / ω.Λ :=
          Finset.sum_le_sum fun P hP => ω.hWeightLeLogDiv P (Finset.mem_filter.1 hP).1
      _ = (∑ P ∈ badLocus p, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
      _ ≤ Real.log (2 * Hn) / ω.Λ := by
          apply div_le_div_of_nonneg_right _ ω.lambda_pos2.le
          refine hBadProdDvd.trans (Real.log_le_log ?_ hDiffAbsBound)
          exact_mod_cast Nat.pos_of_ne_zero hm
  have hcard : (M.offDiag.card : ℝ) ≤ ((N.card : ℝ) + 1) ^ 2 := by
    rw [← hCardM, sq]
    exact_mod_cast (Finset.offDiag_card M).le.trans (Nat.sub_le _ _)
  have hL : 0 ≤ Real.log (2 * Hn) / ω.Λ :=
    div_nonneg (Real.log_nonneg (by linarith)) ω.lambda_pos2.le
  unfold PrimeWeights2.ForMostGoodPrimes
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := M.offDiag.biUnion badLocus) ?_
    fun P _ _ => ω.nonneg P) ?_
  · intro P hP
    simp only [Finset.mem_filter, Set.InjOn, not_forall] at hP
    obtain ⟨hPMem, a, ha, b, hb, hab, hNonzero⟩ := hP
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hNonzero⟩, Finset.mem_filter.2 ⟨hPMem, ?_⟩⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (P : ℕ)).1 hab.symm
    exact Int.natCast_dvd.1 h
  · calc ∑ P ∈ M.offDiag.biUnion badLocus, ω.w P ≤ ∑ p ∈ M.offDiag, ∑ P ∈ badLocus p, ω.w P :=
          sum_bi_union_le_sum_of_nonneg2 _ _ _ ω.nonneg
      _ ≤ ∑ p ∈ M.offDiag, Real.log (2 * Hn) / ω.Λ := Finset.sum_le_sum hBadWeightBound
      _ = (M.offDiag.card : ℝ) * (Real.log (2 * Hn) / ω.Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N.card : ℝ) + 1) ^ 2 * (Real.log (2 * Hn) / ω.Λ) := mul_le_mul_of_nonneg_right hcard hL
      _ = ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ := by ring

end ZeroEstimates
