/- Reading edition
Expresses prime weights using the number field degree and bounds their sums over a single
rational prime or over primes below a cutoff with reciprocal weighting.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.F.FrobeniusPairFinitenessAndCounts

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.WeightedNormEstimates2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logPrimeWeight_eq_log_div_finrank (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (p : Place2 L) :
    w.logPrimeWeight p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.logPrimeWeight]
  rw [← Module.finrank_eq_card_basis w.b]

theorem log_prime_weight_nonneg2 (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (p : Place2 L) : 0 ≤ w.logPrimeWeight p := by
  rw [logPrimeWeight_eq_log_div_finrank]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem sum_reciprocal_le_one_add_log (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem sum_logPrimeWeight_div_prime_le (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (M : ℕ) (s : Finset (Place2 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.logPrimeWeight p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ ZeroEstimates.Field.Quantitative2.pairsOver (L := L) S :=
    fun p hp => (ZeroEstimates.Field.Quantitative2.mem_pairsOver S p).2 ((hS _).2 (hs p hp))
  have h := ZeroEstimates.Field.Quantitative2.sum_pairsOver_log (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.logPrimeWeight p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ ZeroEstimates.Field.Quantitative2.pairsOver (L := L) S,
          w.logPrimeWeight p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (log_prime_weight_nonneg2 w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => Good L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [logPrimeWeight_eq_log_div_finrank]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have hPLeM : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast hPLeM)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (sum_reciprocal_le_one_add_log M)) hLogMNonneg
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem sum_logPrimeWeight_over_prime_le (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (Q : ℕ) (s : Finset (Place2 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.logPrimeWeight p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ ZeroEstimates.Field.Quantitative2.pairsOver (L := L) {p₀.1.P} := fun p hp => by
      rw [ZeroEstimates.Field.Quantitative2.mem_pairsOver, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := ZeroEstimates.Field.Quantitative2.sum_pairsOver_log (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.logPrimeWeight p
        ≤ ∑ p ∈ ZeroEstimates.Field.Quantitative2.pairsOver (L := L) {p₀.1.P}, w.logPrimeWeight p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_prime_weight_nonneg2 w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => Good L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [logPrimeWeight_eq_log_div_finrank, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end ZetaTheory.WeightedNormEstimates2

end
