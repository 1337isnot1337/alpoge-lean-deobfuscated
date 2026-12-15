/- Reading edition
Defines the valuation 2^(−multiplicity) attached to a prime in a domain, verifies its
multiplicativity and ultrametric inequality, and uses it to show non-integral fractions
have a valuation exceeding one.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

open scoped NNReal

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

namespace PrimeValuationProof

def halfPow (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma halfPow_add (m n : ℕ∞) : halfPow (m + n) = halfPow m * halfPow n := by
  induction m using ENat.recTopCoe with
  | top => simp [halfPow]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [halfPow]
    | coe n =>
      simp only [halfPow, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma halfPow_antitone : Antitone halfPow := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [halfPow]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [halfPow, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma halfPow_le_one (n : ℕ∞) : halfPow n ≤ 1 := by
  simpa [halfPow] using halfPow_antitone (zero_le : (0 : ℕ∞) ≤ n)

lemma halfPow_pos {n : ℕ∞} (hn : n ≠ ⊤) : 0 < halfPow n := by
  simp [halfPow, hn]

lemma halfPow_strictAnti {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : halfPow n < halfPow m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [halfPow, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def primeAdicValuation {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := halfPow (emultiplicity p a)
  map_zero' := by simp [halfPow, emultiplicity_zero_right]
  map_one' := by simp [halfPow, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, halfPow_add]
  map_add_le_max' a b := by
    refine (halfPow_antitone min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma primeAdicValuation_apply {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    primeAdicValuation hp a = halfPow (emultiplicity p a) := rfl

end PrimeValuationProof

open PrimeValuationProof in
theorem nonintegral_valuation_holds : ufdNonintegralValuationStatement := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hbNeZero).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (primeAdicValuation hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, primeAdicValuation_apply]
    exact (halfPow_pos (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(primeAdicValuation hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, primeAdicValuation_apply]
    exact halfPow_le_one _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, primeAdicValuation_apply, primeAdicValuation_apply,
      one_lt_div (halfPow_pos (hfin b hbNeZero))]
    exact halfPow_strictAnti hlt (hfin b hbNeZero)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
