/- Reading edition
Constructs injective small integer labels avoiding two given values, together with lifts
of residues mod q0, with logarithmic height at most T and remaining distinct modulo most
good primes.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.I.InjectiveReductionMostPrimes

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem exists_distinct_small_labels (ω : PrimeWeights2) {T : ℝ} (hT : 1 ≤ T) (k q₀ : ℕ) [NeZero q₀] {u u' : ℤ}
    (hu : Real.log (1 + |(u : ℝ)|) ≤ T) (hu' : Real.log (1 + |(u' : ℝ)|) ≤ T)
    (hk : Real.log (1 + (k + 2 + q₀ : ℝ)) ≤ T) :
    ∃ (c : Fin k → ℤ) (ul : ZMod q₀ → ℤ), Function.Injective c ∧
      (∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u') ∧
      (∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀) ∧
      (∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) ∧ (∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T) ∧
      ω.ForMostGoodPrimes (4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ) fun P =>
        Function.Injective (fun v => (c v : ZMod (P : ℕ))) ∧
          ∀ v, (c v : ZMod (P : ℕ)) ≠ u ∧ (c v : ZMod (P : ℕ)) ≠ u' := by
  classical
  have hTNonneg : (0 : ℝ) ≤ T := le_trans zero_le_one hT
  have hLogLeToLeExp : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ T → x ≤ Real.exp T := by
    intro x hx h
    have h1 : 1 + x ≤ Real.exp T := (Real.log_le_iff_le_exp (by linarith)).1 h
    linarith
  have hKLeExp : (k : ℝ) + 2 + q₀ ≤ Real.exp T := hLogLeToLeExp _ (by positivity) hk
  have hULeExp : |(u : ℝ)| ≤ Real.exp T := hLogLeToLeExp _ (abs_nonneg _) hu
  have hUPrimeLeExp : |(u' : ℝ)| ≤ Real.exp T := hLogLeToLeExp _ (abs_nonneg _) hu'
  set S : Finset ℤ := ((Finset.Icc (1 : ℤ) (k + 2)).erase u).erase u' with hS
  have hIccCard : (Finset.Icc (1 : ℤ) (k + 2)).card = k + 2 := by
    rw [Int.card_Icc]; omega
  have hKLeCard : k ≤ S.card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.Icc (1 : ℤ) (k + 2)) (a := u)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.Icc (1 : ℤ) (k + 2)).erase u) (a := u')
    rw [hIccCard] at h1
    rw [hS]; omega
  obtain ⟨t, htSubset, htc⟩ := Finset.exists_subset_card_eq hKLeCard
  let c : Fin k → ℤ := fun i => t.orderEmbOfFin htc i
  have hCInj : Function.Injective c := (t.orderEmbOfFin htc).injective
  have hCMem : ∀ v, c v ∈ S := fun v => htSubset (Finset.orderEmbOfFin_mem t htc v)
  have hc : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u' := by
    intro v
    have h := hCMem v
    rw [hS, Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at h
    exact ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩
  have hcR : ∀ v, |(c v : ℝ)| ≤ (k : ℝ) + 2 := by
    intro v
    obtain ⟨h1, h2, -, -⟩ := hc v
    have hDistConeLe : (1 : ℝ) ≤ c v := by exact_mod_cast h1
    have h2' : (c v : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]; exact h2'
  have hQ0Nonneg : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hCAbsLe : ∀ v, |(c v : ℝ)| ≤ Real.exp T := fun v => by linarith [hcR v]
  let ul : ZMod q₀ → ℤ := fun v =>
    (k : ℤ) + 3 + ((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℤ)
  have hul : ∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀ := by
    intro v
    have hValLt := ZMod.val_lt (v - (((k : ℤ) + 3 : ℤ) : ZMod q₀))
    refine ⟨?_, ?_, ?_⟩
    · have hx : ((((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ZMod q₀) =
          v - (((k : ℤ) + 3 : ℤ) : ZMod q₀) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      change ((((k : ℤ) + 3) + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ℤ) : ZMod q₀) = v
      rw [Int.cast_add, hx]; ring
    · change (k : ℤ) + 2 < (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ)
      omega
    · change (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) ≤ k + 2 + q₀
      omega
  have hUlAbsLe : ∀ v, |(ul v : ℝ)| ≤ (k : ℝ) + 2 + q₀ := by
    intro v
    obtain ⟨-, h1, h2⟩ := hul v
    have hDistConeLe : ((k : ℤ) : ℝ) + 2 < (ul v : ℝ) := by exact_mod_cast h1
    have h2' : (ul v : ℝ) ≤ ((k : ℤ) : ℝ) + 2 + ((q₀ : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at hDistConeLe h2'
    rw [abs_of_nonneg (by positivity)]; exact h2'
  have hLogLeT : ∀ x : ℝ, 0 ≤ x → x ≤ (k : ℝ) + 2 + q₀ → Real.log (1 + x) ≤ T := fun x hx hxk =>
    le_trans (Real.log_le_log (by linarith) (by linarith)) hk
  obtain ⟨N, s, hsN, hLeading, hLocU, huPrime, hcard, hCases⟩ : ∃ (N : Finset ℤ) (s : ℤ), s ∉ N ∧
      (∀ v, c v ∈ insert s N) ∧ u ∈ insert s N ∧ u' ∈ insert s N ∧ N.card ≤ k + 1 ∧
      ∀ x ∈ insert s N, x = u ∨ x = u' ∨ ∃ v, c v = x := by
    by_cases hPDvdSub : u = u'
    · refine ⟨Finset.univ.image c, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun v h => (hc v).2.2.1 h
      · intro v; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v))
      · exact Finset.mem_insert_self _ _
      · rw [← hPDvdSub]; exact Finset.mem_insert_self _ _
      · exact le_trans Finset.card_image_le (by simp)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inl h
        · obtain ⟨v, -, hWitness⟩ := Finset.mem_image.1 h
          exact Or.inr (Or.inr ⟨v, hWitness⟩)
    · refine ⟨insert u (Finset.univ.image c), u', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨fun h => hPDvdSub h.symm, fun v h => (hc v).2.2.2 h⟩
      · intro v
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact le_trans (Finset.card_insert_le _ _)
          (by have := (Finset.card_image_le (s := Finset.univ) (f := c)); simp at this; omega)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inr (Or.inl h)
        rcases Finset.mem_insert.1 h with h' | h'
        · exact Or.inl h'
        · obtain ⟨v, -, hWitness⟩ := Finset.mem_image.1 h'
          exact Or.inr (Or.inr ⟨v, hWitness⟩)
  have hbound : ∀ x ∈ insert s N, |(x : ℝ)| ≤ Real.exp T := by
    intro x hx
    rcases hCases x hx with h | h | ⟨v, h⟩
    · rw [h]; exact hULeExp
    · rw [h]; exact hUPrimeLeExp
    · rw [← h]; exact hCAbsLe v
  have hOneLeExp : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hTNonneg
  have hM := most_primes_injOn_reduction ω (N := N) (s := s) (Hn := Real.exp T) hOneLeExp
    (fun x hx => hbound x (Finset.mem_insert_of_mem hx)) hsN (hbound s (Finset.mem_insert_self _ _))
  have hLogTwoExpLe : Real.log (2 * Real.exp T) ≤ T + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos T).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogTwoExpNonneg : 0 ≤ Real.log (2 * Real.exp T) :=
    Real.log_nonneg (by linarith)
  have hCardSqLe : ((N.card : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
    have h : (N.card : ℝ) ≤ k + 1 := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
    nlinarith
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Real.exp T) / ω.Λ ≤
      4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ :=
    (div_le_div_iff_of_pos_right ω.lambda_pos2).2 (mul_le_mul hCardSqLe hLogTwoExpLe hLogTwoExpNonneg (by positivity))
  refine ⟨c, ul, hCInj, hc, hul, fun v => hLogLeT _ (abs_nonneg _) (by linarith [hcR v]),
    fun v => hLogLeT _ (abs_nonneg _) (hUlAbsLe v), ?_⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM hw fun P _ hP => ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · intro a b hab
    exact hCInj (hP (Finset.mem_coe.2 (hLeading a)) (Finset.mem_coe.2 (hLeading b)) hab)
  · intro h
    exact (hc v).2.2.1 (hP (Finset.mem_coe.2 (hLeading v)) (Finset.mem_coe.2 hLocU) h)
  · intro h
    exact (hc v).2.2.2 (hP (Finset.mem_coe.2 (hLeading v)) (Finset.mem_coe.2 huPrime) h)

end ZeroEstimates
