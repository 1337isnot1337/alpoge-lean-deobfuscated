/- Reading edition
Builds rational approximants whose distance from box sums, list folds, finite-set sums and
box averages is at most δ, with height and ratio bounds controlled by S and valid for most
good primes.
-/

module
public import P.AuxiliaryBounds.D.DegreeControlledRationalBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

theorem param_bounds_le_pow_seven {S T n baseSubmodule : ℝ} (hS : 100 ≤ S) (hTPos4 : 0 ≤ T) (hT : T ≤ S ^ 2) (hnNonneg : 0 ≤ n) (hn : n ≤ S)
    (hBs : baseSubmodule ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ baseSubmodule + n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogSLeS : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h3 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ S ^ 3 := by gcongr
  have h4 : S ^ 2 ≤ S ^ 4 := by
    have e : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    rw [e]
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h7 : 10 ^ 6 * S ^ 4 ≤ S ^ 7 := by
    have e : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hScaledLogSLe : n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hLogNonneg) hS0.le
    exact mul_le_mul (by linarith) hLogSLeS hLogNonneg (by positivity)
  have hSumBLeSSq : baseSubmodule ≤ S ^ 2 := by
    calc baseSubmodule ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have hPolynomialExpansion : S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) = 7 * 10 ^ 4 * S ^ 4 + 14 * 10 ^ 4 * S ^ 2 := by ring
  rw [hPolynomialExpansion] at hScaledLogSLe
  refine ⟨by linarith, by linarith, by linarith⟩

theorem dist_reduceFiltration_zero_le (P : Nat.Primes) : dist (A.restrictValue P 0) 0 ≤ 0 := by
  show norm2 (A.restrictValue P 0) ≤ 0
  rw [ArithmeticModel.norm_reduce, normOf_zero]

theorem exists_rational_partial_sums (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (hMulDivCancel : N * δ ≤ 1)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (hTSqLe6 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ w, IsRat d w (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
      dist w (PrimeCoordinates.boxSum u j) ≤ j * δ ∧
      ω.ForMostGoodPrimes (j * δ) fun P => dist (A.restrictValue P w) (PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hSizePos2 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 (mass_sub_eq_one A)
  have hTPos4 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => hSizePos2 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.topPath hA
    · simp [PrimeCoordinates.boxSum]
    · simpa [PrimeCoordinates.boxSum] using
        PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (A.restrictValue P 0) 0 ≤ 0) fun P _ => dist_reduceFiltration_zero_le P
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hd, hm⟩ := ih (by omega)
    have hJLtN : j < N := by omega
    have hCastJLeS : (j : ℝ) ≤ S := le_trans (by exact_mod_cast hJLtN.le) hN
    have hJDeltaLeOne : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) hDeltaNonneg) hMulDivCancel
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => hSizePos2 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have hAtJ := hSizePos2 j hJLtN
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans hJLtN)
      simpa using this
    obtain ⟨hStepBound22, hOneLeT5, hSumLeG2⟩ := param_bounds_le_pow_seven hS hTPos4 hTSqLe6 (Nat.cast_nonneg j) hCastJLeS hBs
    have hSumNonneg28 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => hSizePos2 i ((Finset.mem_range.1 hi).trans hJLtN)
    obtain ⟨w', hw', hd', hm'⟩ := exists_rat_box_sum_approx hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j hJLtN]) hSumLeG2 (by linarith [hB j hJLtN]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hw (hu j hJLtN)
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 ^ 4 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (PrimeCoordinates.boxSum u (j + 1)) ≤ dist w' (w ⊞₂ u j) + dist (w ⊞₂ u j) (PrimeCoordinates.boxSum u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist w (PrimeCoordinates.boxSum u j) + dist (u j) (u j)) := add_le_add hd' (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (A.restrictValue P w') (PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) (j + 1))
          ≤ dist (A.restrictValue P w') (A.restrictValue P w ⊞₂ A.restrictValue P (u j)) +
            dist (A.restrictValue P w ⊞₂ A.restrictValue P (u j)) (PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) j ⊞₂ A.restrictValue P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (A.restrictValue P w) (PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) j) +
            dist (A.restrictValue P (u j)) (A.restrictValue P (u j))) := add_le_add hP.2.1 (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem exists_rational_list_sum (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → A.M.F} {R B : σ → ℝ} (hTSqLe6 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ w, IsRat d w ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
        dist w ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.ForMostGoodPrimes (l.length * δ) fun P =>
          dist (A.restrictValue P w) ((l.map fun i => A.restrictValue P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.topPath hA
    · simp
    · simpa using
        PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (A.restrictValue P 0) 0 ≤ 0) fun P _ => dist_reduceFiltration_zero_le P
  | cons a l ih =>
    intro hlen hLengthDelta hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hLengthDelta hsum ⊢
    push_cast at hlen hLengthDelta ⊢
    obtain ⟨hua, hRaLeS, hBaLeS⟩ := hl a (List.mem_cons_self ..)
    have hRaNonneg : 0 ≤ R a := hua.range.radius_nonneg2 (mass_sub_eq_one A)
    have hl' : ∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hTailLengthLeS : (l.length : ℝ) ≤ S := by linarith
    have hTailLengthDeltaLeOne : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨w, hw, hd, hm⟩ := ih hTailLengthLeS hTailLengthDeltaLeOne hl' (by linarith)
    have hSumRNonneg : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg2 (mass_sub_eq_one A)
    have hTPos4 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨hStepBound22, hOneLeT5, hSumLeG2⟩ := param_bounds_le_pow_seven hS hTPos4 hTSqLe6 (Nat.cast_nonneg _) hTailLengthLeS hBs
    have hSumRAddErrorNonneg : 0 ≤ (l.map R).sum + l.length * δ := hw.range.radius_nonneg2 (mass_sub_eq_one A)
    obtain ⟨w', hw', hd', hm'⟩ := exists_rat_box_sum_approx hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) hSumLeG2
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hw
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 ^ 4 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist w' (u a ⊞₂ w) + dist (u a ⊞₂ w) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist w ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (A.restrictValue P w') (A.restrictValue P (u a) ⊞₂ (l.map fun i => A.restrictValue P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (A.restrictValue P w') (A.restrictValue P (u a) ⊞₂ A.restrictValue P w) +
            dist (A.restrictValue P (u a) ⊞₂ A.restrictValue P w)
              (A.restrictValue P (u a) ⊞₂ (l.map fun i => A.restrictValue P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (A.restrictValue P (u a)) (A.restrictValue P (u a)) +
            dist (A.restrictValue P w) ((l.map fun i => A.restrictValue P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem exists_rational_range_sum (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 2 * 10 ^ 5 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist w (PrimeCoordinates.boxSum u N) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (A.restrictValue P w) (PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSizePos2 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 (mass_sub_eq_one A)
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
    refine ⟨0, (IsRat.topPath hA).mono (by simp; linarith) (by simp), by simp [PrimeCoordinates.boxSum]; linarith, ?_⟩
    exact PrimeWeights2.ForMostGoodPrimes.mono ω
      (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (A.restrictValue P 0) 0 ≤ 0) fun P _ => dist_reduceFiltration_zero_le P) hDeltaNonneg.le
      fun P _ h => show dist (A.restrictValue P 0) 0 ≤ δ by linarith
  · have hNPos : (0 : ℝ) < N := by exact_mod_cast hNCase
    have hInvPowLeDiv : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   hInvPowLe5
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ hDeltaNonneg.le hδ hNPos hN
    have hDivLeOne : δ / N ≤ 1 := le_trans (div_le_self hDeltaNonneg.le (Nat.one_le_cast.2 hNCase)) hδ₁
    have hMulDivCancel : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := exists_rational_partial_sums hA ω hS hInvPowLeDiv hDivLeOne hN (by rw [hMulDivCancel]; exact hδ₁) hu hR hB
      le_rfl hTS hΛ N le_rfl
    rw [hMulDivCancel] at hd hm
    refine ⟨w, hw.mono (by rw [hMulDivCancel]) ?_, hd, hm⟩
    have hSumNonneg28 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => hSizePos2 i (Finset.mem_range.1 hi)
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ Finset.range N, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ Finset.range N, R i + 1) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNPos.le hLogNonneg)
    nlinarith

theorem exists_rational_finset_sum (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → A.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, IsRat d (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 2 * 10 ^ 5 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist w (coneSum s u) ≤ δ ∧ ω.ForMostGoodPrimes δ fun P => dist (A.restrictValue P w) (coneSum s fun i => A.restrictValue P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSizePos2 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg2 (mass_sub_eq_one A)
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hInvPowLe5 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have hListSumREq : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hc0 | hc0
  · have hSEmpty : s = ∅ := Finset.card_eq_zero.1 hc0
    subst hSEmpty
    refine ⟨0, (IsRat.topPath hA).mono (by simp; linarith) (by simp), by simp [PrimeCoordinates.coneSum]; linarith, ?_⟩
    exact PrimeWeights2.ForMostGoodPrimes.mono ω
      (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun P => dist (A.restrictValue P 0) 0 ≤ 0) fun P _ => dist_reduceFiltration_zero_le P) hDeltaNonneg.le
      fun P _ h => by simpa [PrimeCoordinates.coneSum] using h.trans hDeltaNonneg.le
  · have hNPos : (0 : ℝ) < s.card := by exact_mod_cast hc0
    have hInvPowLeDiv : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := hInvPowLe5
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ hDeltaNonneg.le hδ hNPos hs
    have hDivLeOne : δ / s.card ≤ 1 := le_trans (div_le_self hDeltaNonneg.le (Nat.one_le_cast.2 hc0)) hδ₁
    have hMulDivCancel : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := exists_rational_list_sum      hA ω (u := u) (R := R) (B := B) hS hInvPowLeDiv hDivLeOne hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, hMulDivCancel]; exact hδ₁) hl (by rw [hListSumREq])
    rw [hlen, hMulDivCancel, hListSumREq, hsB] at hw
    rw [hlen, hMulDivCancel] at hd hm
    refine ⟨w, hw.mono le_rfl ?_, hd, hm⟩
    have hSumNonneg28 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hSizePos2
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ s, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ s, R i + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNPos.le hLogNonneg)
    nlinarith

theorem exists_rational_box_average (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℝ} (hu : ∀ i < N, IsRat d (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 2 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧ dist w (PrimeCoordinates.boxAverage u N) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (A.restrictValue P w) (PrimeCoordinates.boxAverage (fun i => A.restrictValue P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hSizePos2 : 0 ≤ R := (hu 0 hN₀).range.radius_nonneg2 (mass_sub_eq_one A)
  obtain ⟨w, hw, hd, hm⟩ := exists_rational_range_sum hA ω (R := fun _ => R) (B := fun _ => B) hS hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc, NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • w, (hw.smul hA c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self hDeltaNonneg.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 2 * 10 ^ 5 * N * (N * R + 1) * Real.log S) =
        B + 2 * 10 ^ 5 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * Real.log S)
    nlinarith
  · show dist (c • w) (c • PrimeCoordinates.boxSum u N) ≤ δ
    rw [MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := w) (y := PrimeCoordinates.boxSum u N)]
  · refine PrimeWeights2.ForMostGoodPrimes.mono ω hm le_rfl fun P _ hP => ?_
    show dist (A.restrictValue P (c • w)) (c • PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) N) ≤ δ
    rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := A.restrictValue P w) (y := PrimeCoordinates.boxSum (fun i => A.restrictValue P (u i)) N)]

end ZeroEstimates
