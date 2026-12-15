/- Reading edition
Proves that constants have zero Laurent coefficients at every nonzero exponent and applies
this fact to expansions at marked points.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing WithZero
open scoped Classical LaurentSeries

namespace ConstantLaurentCoefficients

theorem coeff_algebraMap_eq_zero_of_ne_zero {K : Type} [Field K] (c : K) {l : ℤ} (h : l ≠ 0) : (algebraMap K K⸨X⸩ c).coeff l = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end ConstantLaurentCoefficients

open ConstantLaurentCoefficients in
theorem marked_expansion_of_coefficient_laws (h : WithPointCount) : CurveHeightHypotheses.markedExpansionValuation := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hPairModel i J hTorusMulJ
  obtain ⟨⟨hOneLeI, hPlaceSubring, hThreeLePow⟩, -, mem, -, step⟩ := h.hExistsPoint K L W hW f m Q ν hPairModel i
  have law := (h.hLaw2 K L (Q i) _).2 J hTorusMulJ
  generalize centerAt (Q i) f = u at *
  have u0 : u ≠ 0 := fun e => by simp [e, Place2.ord2] at hOneLeI
  have hValNeZero : (ν.points9 i).1.reduce2 u ≠ 0 := fun e => by simp [e, Place2.ord2] at hThreeLePow
  have reg : ∀ z ∈ markedSubring ν i, (Q i).1 z ≤ exp 0 := fun z hz => ((mem z).1 hz).2 _ (ν.centre i).symm
  have neg : ∀ z ∈ markedSubring ν i, ∀ l < 0, (J z).coeff l = 0 := fun z hz l hl =>
    ((law z).1 0).1 (reg z hz) l (by omega)
  have zero : ∀ z ∈ markedSubring ν i, (J z).coeff 0 = (Q i).ev z := fun z hz => by
    simpa using (law z).2.1 0 (reg z hz)
  have succ : ∀ z, ∀ l : ℤ, l ≠ 0 → (J z).coeff l = (J (centerAt (Q i) z / u)).coeff (l - 1) := fun z l hl => by
    rw [← (law _).2.2 1 (l - 1), zpow_one, div_mul_cancel₀ _ u0, sub_add_cancel, map_sub, J.commutes,
      HahnSeries.coeff_sub, coeff_algebraMap_eq_zero_of_ne_zero _ hl, sub_zero]
  have int : ∀ n : ℕ, ∀ z ∈ markedSubring ν i, (J z).coeff n ∈ W := fun n => by
    induction n with
    | zero => exact fun z hz => (zero z hz).symm ▸ (step z hz).1
    | succ n ih =>
      intro z hz
      rw [succ z _ (by omega), Nat.cast_succ, add_sub_cancel_right]
      exact ih _ (step z hz).2.1
  intro z hz
  refine ⟨fun l => ?_, fun n => ?_⟩
  · rcases lt_or_ge l 0 with hl | hl
    · rw [neg z hz l hl]
      exact W.zero_mem
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
      exact int n z hz
  induction n generalizing z with
  | zero =>
    refine iff_of_true (fun l hl => ?_) (by simpa using (step z hz).2.2.1)
    rw [neg z hz l hl, map_zero]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨hStepMem, hMemOpen, -, hStepT⟩ := step z hz
    by_cases ha : W.valuation ((Q i).ev z) < 1
    · have e : (ν.points9 i).1.reduce2 z = (ν.points9 i).1.reduce2 (centerAt (Q i) z / u) * (ν.points9 i).1.reduce2 u := by
        have c := (ν.points9 i).1.reduce_algebraMap3 ⟨_, hStepMem⟩
        rw [(residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨_, hStepMem⟩).2 ha), map_zero] at c
        rw [← ResidualTranscendentalValuation.residue_mul2 _ ((mem _).1 hMemOpen).1 ((mem _).1 hPlaceSubring).1, div_mul_cancel₀ _ u0,
          ResidualTranscendentalValuation.reduce_sub5 _ ((mem _).1 hz).1 (((ν.points9 i).1.above _).2 hStepMem), c, sub_zero]
      rw [e, map_mul, (ν.points9 i).2.v_eq_sum_V hValNeZero, hThreeLePow, Nat.cast_succ, neg_add, exp_add,
        mul_le_mul_iff_left₀ exp_pos, ← ih _ hMemOpen]
      refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
      · rcases lt_or_ge l 0 with h0 | h0
        · rw [neg _ hMemOpen l h0, map_zero]
          exact zero_lt_one
        · have := H (l + 1) (by omega)
          rwa [succ z _ (by omega), add_sub_cancel_right] at this
      · rcases eq_or_ne l 0 with rfl | h0
        · rwa [zero z hz]
        · rw [succ z l h0]
          exact H _ (by omega)
    · refine iff_of_false (fun H => ha (zero z hz ▸ H 0 (by omega))) fun H => ha (hStepT.2 (H.trans_lt ?_))
      rw [← exp_zero, exp_lt_exp]
      omega

end ArithmeticCore.Pipeline.CurveHeightHypotheses
