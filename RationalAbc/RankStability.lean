import RationalAbc.RankEvaluation

/-!
# Recovering global rank distance from a common local comparison

If two global cuts approximate the same family of local subspaces,
their join and their meet also approximate that family. At a prime
outside the union of the exceptional sets, rank preservation bounds
the difference of the two global ranks.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ}
  {b C Q : ℕ} {B : IntegerFrame (T := T) S J} {G : ResidueGeometry A} {D : RankReduction G}
  {X Y : D.carrier} {U : LocalValues G T}

-- Project 11 · P.M72146 · lines 139–169
theorem Approximates.same_local (pre : Preconditions S b C J t Q) (samples : B.HasSamples)
    {ρ ρ' : ℝ} {c c' : ℕ} (hx : B.Approximates D X U ρ c) (hy : B.Approximates D Y U ρ' c')
    (hc : c + c' ≤ Q ^ 9) : rankGap D.rank X Y ≤ 2 * (ρ + ρ' + 1 / (Q : ℝ) ^ 60) := by
  obtain ⟨join, meet⟩ := hx.combine pre hy hc
  have hJ := pre.scale.J_large
  have hJ0 : 0 < J := by linarith
  have hroom : ((c + c' + 1 : ℕ) : ℝ) * J ^ 6 + ((c + c' + 1 : ℕ) : ℝ) * J ^ 6 + 0 <
      S.primes.card := by
    have bound : (c : ℝ) + c' ≤ J :=
      (show (c : ℝ) + c' ≤ (Q : ℝ) ^ 9 by exact_mod_cast hc).trans
        (pre.power_le_J (by norm_num))
    have le := mul_le_mul_of_nonneg_right (show (c : ℝ) + c' + 1 ≤ 2 * J by linarith)
      (show 0 ≤ J ^ 6 by positivity)
    have lt := mul_lt_mul_of_pos_left (show (8 : ℝ) < J ^ 2 by nlinarith)
      (show 0 < J ^ 7 by positivity)
    push_cast
    linarith [pre.num.count_lower]
  obtain ⟨P, _, ⟨hjoin, hmeet⟩, E, hE⟩ := exception_exists S _ _
    (exception_and S _ _ _ _ (exception_and S _ _ _ _ join.2.2 meet.2.2) samples) hroom
  have ht : 0 ≤ tolerance J := by unfold tolerance; positivity
  have he : A.coupled ((P : ℕ) ^ T.n) B.Z E (90 * tolerance J) :=
    ⟨hE.1, hE.2.trans (by linarith)⟩
  have sup := hjoin.2 E he
  have inf := hmeet.2 E he
  simp only [sup_idem] at sup
  simp only [inf_idem] at inf
  have u := ((D.localRank P).abs_sub _ _).trans sup
  have v := ((D.localRank P).abs_sub _ _).trans inf
  rw [D.rank_red, abs_le] at u v
  unfold rankGap
  linarith [u.2, v.1]

-- Project 11 · P.M11911 · lines 45–58
theorem Approximates.same_cut (pre : Preconditions S b C J t Q) (samples : B.HasSamples)
    (hx : B.Approximates D X U (1 / (Q : ℝ) ^ 32) 3)
    (hy : B.Approximates D Y U (1 / (Q : ℝ) ^ 32) 3) :
    rankGap D.rank X Y ≤ 1 / (Q : ℝ) ^ 30 := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hc : 3 + 3 ≤ Q ^ 9 := le_trans (show 3 + 3 ≤ Q by have := pre.large; omega)
    (Nat.le_self_pow (by norm_num) _)
  have h₁ : 1 / (Q : ℝ) ^ 60 ≤ 1 / (Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h₂ : 6 * (1 / (Q : ℝ) ^ 32) ≤ 1 / (Q : ℝ) ^ 30 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 6 ≤ (Q : ℝ) ^ 2 by nlinarith)
      (show 0 ≤ (Q : ℝ) ^ 30 by positivity)
    linarith
  linarith [hx.same_local pre samples hy hc]

end IntegerFrame

-- Project 11 · P.M11911 · lines 29–43
-- The geometric cost is proportional to the square root of rank
-- distance. A Q⁻³⁰ distance leaves Q⁻⁷ after the Q⁸ expansion.
theorem potential_shift_bound {q : Nat.Primes} {Q : ℕ} {δ r lam J : ℝ}
    (hQ : (100 : ℝ) ≤ Q) (hδ : δ ≤ 1 / (Q : ℝ) ^ 30) (hr : 0 ≤ r)
    (h : Real.log (q : ℕ) * r ≤ (Q : ℝ) ^ 8 * lam * J) :
    Real.log (q : ℕ) * (√δ * r) ≤ lam / (Q : ℝ) ^ 7 * J := by
  have hp : 0 < (Q : ℝ) := by linarith
  have hs : √δ ≤ 1 / (Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have hl : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (Q : ℝ) ^ 15 * ((Q : ℝ) ^ 8 * lam * J) :=
        mul_le_mul hs h (mul_nonneg hl hr) (by positivity)
    _ = lam / (Q : ℝ) ^ 7 * J := by field_simp

end Selection

end RationalAbcReading.Preliminary
