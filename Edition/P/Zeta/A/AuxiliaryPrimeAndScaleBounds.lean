/- Reading edition
Provides elementary scale and number-field lemmas, including base-Q power bracketing of
reals, a cardinality-times-logarithm bound on finite place sums, and existence of an
unramified prime at least five.
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PrimeScaleAux

theorem exists_pow_mul_bracket {Q : ℕ} (hQ : 2 ≤ Q) {u q : ℝ} (hu : 0 < u) (hULeQ : u ≤ q) :
    ∃ r : ℕ, (Q : ℝ) ^ r * u ≤ q ∧ q < (Q : ℝ) ^ (r + 1) * u := by
  classical
  have hOneLtQ : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hex : ∃ r : ℕ, q < (Q : ℝ) ^ r * u := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (q / u) hOneLtQ
    exact ⟨r, by rwa [div_lt_iff₀ hu] at hr⟩
  have hr₀ : q < (Q : ℝ) ^ Nat.find hex * u := Nat.find_spec hex
  have hFindNeZero : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hr₀
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hFindNeZero
  refine ⟨r, ?_, by rw [show r + 1 = Nat.find hex by omega]; exact hr₀⟩
  exact not_lt.mp (Nat.find_min hex (show r < Nat.find hex by omega))

theorem sum_bound_le_card_log_mul_len {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) {M ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hP : ∀ p ∈ s, ((p.1.P : ℕ) : ℝ) ≤ M) (hlen : ∀ p ∈ s, (S p).len ≤ ℓ) :
    doubleLowerThreshold S s ≤ s.card * (Real.log M * ℓ) := by
  unfold doubleLowerThreshold
  calc ∑ p ∈ s, h.logPrimeWeight p * (S p).len ≤ ∑ _p ∈ s, Real.log M * ℓ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.pos
        have hLogPNonneg : 0 ≤ Real.log ((p.1.P : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hw0 : 0 ≤ h.logPrimeWeight p := div_nonneg hLogPNonneg (Nat.cast_nonneg _)
        have hw : h.logPrimeWeight p ≤ Real.log M := by
          have hLogPLeLogM : Real.log ((p.1.P : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hP0 (hP p hp)
          refine le_trans ?_ hLogPLeLogM
          unfold Ext.logPrimeWeight
          rcases Nat.eq_zero_or_pos (Fintype.card h.D) with h0 | h0
          · rw [h0, Nat.cast_zero, div_zero]; exact hLogPNonneg
          · exact div_le_self hLogPNonneg (by exact_mod_cast h0)
        calc h.logPrimeWeight p * (S p).len ≤ h.logPrimeWeight p * ℓ := mul_le_mul_of_nonneg_left (hlen p hp) hw0
          _ ≤ Real.log M * ℓ := mul_le_mul_of_nonneg_right hw hℓ
    _ = s.card * (Real.log M * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem exists_prime_ge_five_not_dvd_discr (L : Type) [Field L] [NumberField L] :
    ∃ Q : ℕ, Q.Prime ∧ 5 ≤ Q ∧ ¬ (Q : ℤ) ∣ NumberField.discr L := by
  obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (5 + (NumberField.discr L).natAbs)
  refine ⟨Q, hQp, by omega, fun hd => ?_⟩
  have h0 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
  have h1 : Q ∣ (NumberField.discr L).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  omega

end PrimeScaleAux

end ZetaTheory
