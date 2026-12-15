/- Reading edition
Builds rational approximants to box sums and box averages of rational points with
controlled height, distance and reduction behavior at most good primes, by iterating a
single addition step along lists.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.W.WeightedPrimeRationalSumApproximation
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem box_sum_bounds_le_pow_seven {c S T n baseSubmodule : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hTPos4 : 0 ≤ T) (hT : T ≤ S ^ 2)
    (hnNonneg : 0 ≤ n) (hn : n ≤ S) (hBs : baseSubmodule ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ baseSubmodule + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hLogSLeS : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have hSqLeFifth : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSCubeLeFifth : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) hLogNonneg
  have hNTermLe : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) hLogSLeS hLogNonneg
      (by positivity)
  have hSumBLeSSq : baseSubmodule ≤ S ^ 2 := by
    calc baseSubmodule ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have hExpandEq : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [hExpandEq] at hNTermLe
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem field_const_nonneg (w : Setup2 L) : 0 ≤ w.supportedSet :=
  le_trans (Nat.cast_nonneg _) w.reduction8.filtrationScore_le_genericInner

private theorem reduce_nnreal_smul (w : Setup2 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.reduce2 P (c • y) = c • w.reduce2 P y := by
  unfold Setup2.reduce2
  split_ifs with hP
  · exact ReductionData6.reduce_smul _ c y
  · first
    | exact (MetricCone.smul_zero2 c).symm
    | exact (_root_.smul_zero2 c).symm

theorem dist_reduce_zero_le_zero (w : Setup2 L) (P : Nat.Primes) : dist (w.reduce2 P 0) 0 ≤ 0 := by
  unfold Setup2.reduce2
  split_ifs with hP
  · show norm2 (w.restrictValue _ 0) ≤ 0
    rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData _ 0).2, normOf_zero]
  · simp

theorem exists_rat_partial_box_sum_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (hMulDiv4 : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (hParam13 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.supportedSet * (T + 2) * Real.log S)) ∧
      dist y (PrimeCoordinates.boxSum u j) ≤ j * δ ∧
      ω.ForMostGoodPrimes (j * δ) fun P => dist (w.reduce2 P y) (PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := field_const_nonneg w
  have hSizePos2 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 w.W.mass
  have hTPos4 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => hSizePos2 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.topPath (h := w.toExt)
    · simp [PrimeCoordinates.boxSum]
    · simpa [PrimeCoordinates.boxSum] using
        PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (w.reduce2 P 0) 0 ≤ 0) fun P _ => dist_reduce_zero_le_zero w P
  | succ j ih =>
    intro hj
    obtain ⟨v, hWitness, hd, hm⟩ := ih (by omega)
    have hJLtN : j < N := by omega
    have hCastJLeS : (j : ℝ) ≤ S := le_trans (by exact_mod_cast hJLtN.le) hN
    have hJDeltaLeOne : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) hDeltaNonneg) hMulDiv4
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => hSizePos2 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have hAtJ := hSizePos2 j hJLtN
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans hJLtN)
      simpa using this
    obtain ⟨hResultFst, hLeBound4, hSumLeG2⟩ := box_sum_bounds_le_pow_seven hS hc0 hc hTPos4 hParam13 (Nat.cast_nonneg j) hCastJLeS hBs
    have hSumNonneg28 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => hSizePos2 i ((Finset.mem_range.1 hi).trans hJLtN)
    obtain ⟨v', hv', hd', hm'⟩ := exists_rat_box_sum_approx w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.supportedSet * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j hJLtN]) hSumLeG2 (by linarith [hB j hJLtN]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hWitness (hu j hJLtN)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.supportedSet * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.supportedSet * (T + 2) * Real.log S := by
        calc 10 * w.supportedSet * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.supportedSet * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.supportedSet * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogNonneg)
          _ = 70 * w.supportedSet * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (PrimeCoordinates.boxSum u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (PrimeCoordinates.boxSum u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (PrimeCoordinates.boxSum u j) + dist (u j) (u j)) := add_le_add hd' (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.reduce2 P v') (PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) (j + 1))
          ≤ dist (w.reduce2 P v') (w.reduce2 P v ⊞₂ w.reduce2 P (u j)) +
            dist (w.reduce2 P v ⊞₂ w.reduce2 P (u j)) (PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) j ⊞₂ w.reduce2 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.reduce2 P v) (PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) j) +
            dist (w.reduce2 P (u j)) (w.reduce2 P (u j))) := add_le_add hP.2.1 (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem exists_rat_foldr_box_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (hParam13 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.supportedSet * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.ForMostGoodPrimes (l.length * δ) fun P =>
          dist (w.reduce2 P y) ((l.map fun i => w.reduce2 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := field_const_nonneg w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.topPath (h := w.toExt)
    · simp
    · simpa using
        PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (w.reduce2 P 0) 0 ≤ 0) fun P _ => dist_reduce_zero_le_zero w P
  | cons a l ih =>
    intro hlen hLengthDelta hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hLengthDelta hsum ⊢
    push_cast at hlen hLengthDelta ⊢
    obtain ⟨hua, hRaLeS, hBaLeS⟩ := hl a (List.mem_cons_self ..)
    have hRNonneg : 0 ≤ R a := hua.range.radius_nonneg2 w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hTailLengthLeS : (l.length : ℝ) ≤ S := by linarith
    have hLenDeltaLe : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, hWitness, hd, hm⟩ := ih hTailLengthLeS hLenDeltaLe hl' (by linarith)
    have hSumRNonneg : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg2 w.W.mass
    have hTPos4 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨hResultFst, hLeBound4, hSumLeG2⟩ := box_sum_bounds_le_pow_seven hS hc0 hc hTPos4 hParam13 (Nat.cast_nonneg _) hTailLengthLeS hBs
    have hSumNonneg : 0 ≤ (l.map R).sum + l.length * δ := hWitness.range.radius_nonneg2 w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := exists_rat_box_sum_approx w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.supportedSet * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) hSumLeG2
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hWitness
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.supportedSet * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.supportedSet * (T + 2) * Real.log S := by
        calc 10 * w.supportedSet * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.supportedSet * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.supportedSet * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogNonneg)
          _ = 70 * w.supportedSet * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.reduce2 P v') (w.reduce2 P (u a) ⊞₂ (l.map fun i => w.reduce2 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.reduce2 P v') (w.reduce2 P (u a) ⊞₂ w.reduce2 P v) +
            dist (w.reduce2 P (u a) ⊞₂ w.reduce2 P v)
              (w.reduce2 P (u a) ⊞₂ (l.map fun i => w.reduce2 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.reduce2 P (u a)) (w.reduce2 P (u a)) +
            dist (w.reduce2 P v) ((l.map fun i => w.reduce2 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem exists_rat_box_sum_approx2 (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.supportedSet * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (PrimeCoordinates.boxSum u N) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P y) (PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_const_nonneg w
  have hSizePos2 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hInvPowLe5 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with hNCase | hNCase
  · subst hNCase
    refine ⟨0, (Ext.IsRat.topPath (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [PrimeCoordinates.boxSum]; linarith, ?_⟩
    exact PrimeWeights2.ForMostGoodPrimes.mono ω
      (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (w.reduce2 P 0) 0 ≤ 0) fun P _ => dist_reduce_zero_le_zero w P) hDeltaNonneg.le
      fun P _ h => show dist (w.reduce2 P 0) 0 ≤ δ by linarith
  · have hNPos : (0 : ℝ) < N := by exact_mod_cast hNCase
    have hInvPowLeDiv : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   hInvPowLe5
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ hDeltaNonneg.le hδ hNPos hN
    have hDivLeOne2 : δ / N ≤ 1 := le_trans (div_le_self hDeltaNonneg.le (Nat.one_le_cast.2 hNCase)) hδ₁
    have hMulDiv4 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, hWitness, hd, hm⟩ := exists_rat_partial_box_sum_approx w ω hω hS hc hInvPowLeDiv hDivLeOne2 hN (by rw [hMulDiv4]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [hMulDiv4] at hd hm
    refine ⟨v, hWitness.mono (by rw [hMulDiv4]) ?_, hd, hm⟩
    have hSumNonneg28 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => hSizePos2 i (Finset.mem_range.1 hi)
    have h1 : 70 * w.supportedSet * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.supportedSet * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 hSumNonneg28]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNPos.le hLogNonneg)
    nlinarith

theorem exists_rational_finset_sum (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.supportedSet * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (coneSum s u) ≤ δ ∧ ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P y) (coneSum s fun i => w.reduce2 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_const_nonneg w
  have hSizePos2 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hInvPowLe5 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have hListSumREq : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have hsEmpty : s = ∅ := Finset.card_eq_zero.1 hs0
    subst hsEmpty
    refine ⟨0, (Ext.IsRat.topPath (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [PrimeCoordinates.coneSum]; linarith, ?_⟩
    exact PrimeWeights2.ForMostGoodPrimes.mono ω
      (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (w.reduce2 P 0) 0 ≤ 0) fun P _ => dist_reduce_zero_le_zero w P) hDeltaNonneg.le
      fun P _ h => by simpa [PrimeCoordinates.coneSum] using h.trans hDeltaNonneg.le
  · have hNPos : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have hInvPowLeDiv : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := hInvPowLe5
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ hDeltaNonneg.le hδ hNPos hs
    have hDivLeOne2 : δ / s.card ≤ 1 := le_trans (div_le_self hDeltaNonneg.le (Nat.one_le_cast.2 hs0)) hδ₁
    have hMulDiv4 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, hWitness, hd, hm⟩ := exists_rat_foldr_box_approx w ω hω (u := u) (R := R) (B := B) hS hc hInvPowLeDiv hDivLeOne2 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, hMulDiv4]; exact hδ₁) hl (by rw [hListSumREq])
    rw [hlen, hMulDiv4, hListSumREq, hsB] at hWitness
    rw [hlen, hMulDiv4] at hd hm
    refine ⟨v, hWitness.mono le_rfl ?_, hd, hm⟩
    have hSumNonneg28 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hSizePos2
    have h1 : 70 * w.supportedSet * (∑ i ∈ s, R i + 2) ≤ 200 * w.supportedSet * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 hSumNonneg28]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNPos.le hLogNonneg)
    nlinarith

theorem exists_rat_box_average_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.supportedSet * N * (R + 1) * Real.log S) ∧ dist y (PrimeCoordinates.boxAverage u N) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P y) (PrimeCoordinates.boxAverage (fun i => w.reduce2 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := field_const_nonneg w
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hSizePos2 : 0 ≤ R := (hu 0 hN₀).range.radius_nonneg2 w.W.mass
  obtain ⟨v, hWitness, hd, hm⟩ := exists_rat_box_sum_approx2 w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hWitness
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hCNonneg : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (hWitness.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self hDeltaNonneg.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.supportedSet * N * (N * R + 1) * Real.log S) =
        B + 200 * w.supportedSet * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.supportedSet * Real.log S)
    nlinarith
  · show dist (c • v) (c • PrimeCoordinates.boxSum u N) ≤ δ
    rw [MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := v) (y := PrimeCoordinates.boxSum u N)]
  · refine PrimeWeights2.ForMostGoodPrimes.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.reduce2 P (c • v)) (c • PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) N) ≤ δ
    rw [reduce_nnreal_smul, MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := w.reduce2 P v) (y := PrimeCoordinates.boxSum (fun i => w.reduce2 P (u i)) N)]

end ZeroEstimates.Field.Quantitative2
