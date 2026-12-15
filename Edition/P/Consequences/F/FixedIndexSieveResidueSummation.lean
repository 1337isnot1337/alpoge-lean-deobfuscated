/- Reading edition
Partitions integer pairs into residue classes modulo n⁶ and combines periodicity with
lattice counts to bound the total error by 48n¹³X^(2/3).
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Finset Real

private def residuePair (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem emod_toNat_eq_iff_modEq {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem residue_pair_mem_range_product {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    residuePair m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [residuePair, mem_product, mem_range]
  omega

private theorem residue_pair_eq_iff_modEq {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : residuePair m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [residuePair, Prod.ext_iff, emod_toNat_eq_iff_modEq hp.1, emod_toNat_eq_iff_modEq hp.2]

private theorem residue_count_error_le {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hXZero : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPowBound8 : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul hXZero.le]; norm_num
  rw [hPowBound8, hPowBound8]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg hXZero.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) hXZero.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg hXZero.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' hXZero.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg hXZero.le _)
  linarith

private noncomputable def residueMainTerm (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  signedWeight n p.1 p.2 *
    (archimedeanVolumeFactor * (discriminantScale2 f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem sieve_residue_sum_error_le (hCount : UnsignedRegionResidueCount) (hper : GlobalSievePeriodicity)
    (hBounded3 : SieveWeightBounds) {f : ℕ → ℤ → ℤ → ℕ} (hf : IsStableAtTwoAndThree f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (hImageAux : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, discriminantForm q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (hNondegU : ∀ q : ℤ × ℤ, discriminantForm q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with residuePair (n ^ 6) q = p, signedDiscriminantCutoff f X n q.1 q.2 - residueMainTerm f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans hImageAux
  have hXZero : 0 < X := zero_lt_one.trans_le hX
  have hResidues : ∀ q ∈ {q ∈ U | residuePair (n ^ 6) q = p},
      signedWeight n q.1 q.2 = signedWeight n p.1 p.2 ∧
      (signedWeight n p.1 p.2 ≠ 0 → discriminantScale2 f n q.1 q.2 = discriminantScale2 f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, residue_pair_eq_iff_modEq hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (signedWeight n p.1 p.2) 0 with hs | hs
  · have hZeroTerm : ∑ q ∈ U with residuePair (n ^ 6) q = p, signedDiscriminantCutoff f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [signedDiscriminantCutoff, (hResidues q hq).1, hs]
    rw [hZeroTerm, residueMainTerm, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := discriminantScale2 f n p.1 p.2
  have hWitness := (hBounded3 f n p.1 p.2).2 hn
  set S := {q ∈ U | residuePair (n ^ 6) q = p ∧ ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with residuePair (n ^ 6) q = p, signedDiscriminantCutoff f X n q.1 q.2 =
      signedWeight n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : residuePair (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | residuePair (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, signedDiscriminantCutoff, (hResidues q hq').1, (hResidues q hq').2 hs, realIndicator]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ discriminantForm q.1 q.2 ≠ 0 ∧
      ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, residue_pair_eq_iff_modEq hp]
    constructor
    · rintro ⟨hq, hClosed4, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, hClosed4⟩
    · rintro ⟨hD0, hD, hA, hClosed4⟩
      refine ⟨hNondegU q hD0 hA (hD.trans ?_), hClosed4, hD⟩
      exact mul_le_mul_of_nonneg_right hWitness.2 hXZero.le
  have hValBound2 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hWitness.2.trans hImageAux) hXZero.le
  have hCount2 := hCount (v * X) (X ^ 2) (mul_pos hWitness.1 hXZero) hValBound2 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(signedWeight n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (hBounded3 f n p.1 p.2).1
  rw [hsum, residueMainTerm, ← mul_sub, abs_mul]
  calc |(signedWeight n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - archimedeanVolumeFactor * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 hCount2 (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact residue_count_error_le hn hX (mul_pos hWitness.1 hXZero).le
          (mul_le_mul_of_nonneg_right hWitness.2 hXZero.le)

theorem fixed_index_estimate_from_residues : FixedIndexEstimateFromResidueCount := by
  intro hCount hper hBounded3 f hf n X hn hImageAux U hU hNondegU
  have hm : 0 < n ^ 6 := by positivity
  have hXZero : 0 ≤ X := (Nat.cast_nonneg n).trans hImageAux
  have hMainBound : archimedeanVolumeFactor * weightedResidueAverage f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), residueMainTerm f X n p := by
    rw [sum_product, weightedResidueAverage, residuePairAverage]
    simp only [residueMainTerm, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((hBounded3 f n a b).2 hn).1.le hXZero]
    ring
  rw [hMainBound, ← sum_fiberwise_of_maps_to (fun q _ => residue_pair_mem_range_product hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with residuePair (n ^ 6) q = p, signedDiscriminantCutoff f X n q.1 q.2 -
          residueMainTerm f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with residuePair (n ^ 6) q = p, signedDiscriminantCutoff f X n q.1 q.2 -
            residueMainTerm f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => sieve_residue_sum_error_le hCount hper hBounded3 hf hn hImageAux hU hNondegU hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end ArithmeticResults.ConductorCount2
