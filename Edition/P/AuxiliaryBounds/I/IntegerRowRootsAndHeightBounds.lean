/- Reading edition
Constructs projective roots of integer matrix rows, proves injectivity under pairwise
independence, and bounds logarithmic heights and exceptional prime contributions.
-/

module
public import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace RowRootEstimates

open Classical in
def firstRowRoot {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) : OnePoint K :=
  if (g 0 0 : K) = 0 then OnePoint.infty else ((-(g 0 1 : K) / (g 0 0 : K) : K) : OnePoint K)

theorem first_row_vanishes_at_root {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) :
    evalFirstRow g (LocalModels.point2 (firstRowRoot (K := K) g)) = 0 := by
  unfold firstRowRoot
  split_ifs with h
  · simp [LocalModels.point2, evalFirstRow, h]
  · simp only [LocalModels.point2, evalFirstRow]
    simp only [OnePoint.elim_some]
    field_simp
    ring

theorem row_det_eq_zero_of_common_zero {K : Type} [Field K] {g h : Matrix (Fin 2) (Fin 2) ℤ} {x : K × K}
    (hx : x ≠ 0) (hg : evalFirstRow g x = 0) (hh : evalFirstRow h x = 0) :
    ((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : K) = 0 := by
  unfold evalFirstRow at hg hh
  push_cast
  have h1 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.1 = 0 := by
    linear_combination (h 0 1 : K) * hg - (g 0 1 : K) * hh
  have h2 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.2 = 0 := by
    linear_combination (g 0 0 : K) * hh - (h 0 0 : K) * hg
  by_contra hNonzero
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left hNonzero
  · exact (mul_eq_zero.1 h2).resolve_left hNonzero

theorem first_row_root_injective {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ}
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) :
    Function.Injective fun v => firstRowRoot (K := ℚ) (mappedLift v) := by
  intro v w hvw
  by_contra hNonzero
  apply hap hNonzero
  have hw : evalFirstRow (mappedLift w) (LocalModels.point2 (firstRowRoot (K := ℚ) (mappedLift v))) = 0 := by
    rw [show firstRowRoot (K := ℚ) (mappedLift v) = firstRowRoot (mappedLift w) from hvw]
    exact first_row_vanishes_at_root (mappedLift w)
  exact_mod_cast row_det_eq_zero_of_common_zero (LocalModels.pointToModel_ne_zero _) (first_row_vanishes_at_root (mappedLift v)) hw

theorem isIntegerStep_of_discreteBounded {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {R : ℕ} (h : IsDiscreteBounded z 1 R) :
    LocalModels.IsIntegerStep z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem bound_nonneg_of_mass_one {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1) {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) :
    0 ≤ R := by
  by_contra hR
  push Not at hR
  have e : (⊥ : L) = ⊤ := (h.2 (-R) (by linarith)).symm.trans h.1
  have hMem := hm
  rw [mass2, ← e, CompleteValuedLattice.val_bot] at hMem
  norm_num at hMem

theorem forMostGoodPrimes_not_dvd (ω : PrimeWeights2) {N : ℤ} (hN : N ≠ 0) :
    ω.ForMostGoodPrimes (Real.log |N| / ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ N := by
  classical
  have hsum : ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log |N| := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hpos : ∀ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), ((P : ℕ) : ℝ) ≠ 0 :=
      fun P _ => by exact_mod_cast P.2.ne_zero
    rw [← Real.log_prod hpos]
    have hdvd : (∏ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), (P : ℕ)) ∣ N.natAbs := by
      have hProdImage := Finset.prod_image (s := ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N))
        (f := fun p : ℕ => p) (g := fun P : Nat.Primes => (P : ℕ)) (fun P _ Q _ h => Subtype.ext h)
      simp only at hProdImage
      rw [← hProdImage]
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp
        exact P.2.prime
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hp
        exact Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
    apply Real.log_le_log
    · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
    · have habs : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]
      exact_mod_cast hle
  have key := ω.forMost_lt_of_weighted_log_sum (fun P => if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0)
    (fun P => by split_ifs <;> norm_num) one_pos hsum
  refine PrimeWeights2.ForMostGoodPrimes.mono ω key (by rw [one_mul]) fun P _ h => ?_
  intro hd
  simp [hd] at h

theorem div_scale_le_third {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have hLambdaPos4 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 :=
    calc X / Λ ≤ 10 ^ 5 * S ^ 7 / Λ := by gcongr
      _ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
  have hSPow12 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  have h2 : 10 ^ 5 * S ^ 7 / S ^ 20 ≤ 1 / S / 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hSPow12 (le_of_lt (pow_pos hS0 8))
    calc 10 ^ 5 * S ^ 7 * (S * 3) = 3 * 10 ^ 5 * S ^ 8 := by ring
      _ ≤ S ^ 12 * S ^ 8 := this
      _ = 1 * S ^ 20 := by ring
  linarith [div_le_div_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 3)]

theorem abs_entry_le_of_height_le {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrixHeight t ≤ H) (i j : Fin 2) :
    |(t i j : ℝ)| ≤ H := by
  have h1 : (t i j).natAbs ≤ matrixHeight t := by
    unfold matrixHeight
    exact Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h2 : |(t i j : ℝ)| = ((t i j).natAbs : ℝ) := by simp [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  exact_mod_cast h1.trans h

theorem log_abs_entry_le_log_height {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrixHeight t ≤ H) {i j : Fin 2}
    (hNonzero : t i j ≠ 0) : Real.log |(t i j : ℝ)| ≤ Real.log H :=
  Real.log_le_log (abs_pos.2 (by exact_mod_cast hNonzero)) (abs_entry_le_of_height_le h i j)

theorem log_abs_row_det_le {g h : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (hH : 1 ≤ H) (hg : matrixHeight g ≤ H)
    (hh : matrixHeight h ≤ H) (hNonzero : g 0 0 * h 0 1 - g 0 1 * h 0 0 ≠ 0) :
    Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 1 + 2 * Real.log H := by
  have hHPos : (0 : ℝ) < H := by exact_mod_cast hH
  have hb : |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 2 * (H : ℝ) ^ 2 := by
    push_cast
    have e1 := abs_entry_le_of_height_le hg 0 0
    have e2 := abs_entry_le_of_height_le hh 0 1
    have hgBound := abs_entry_le_of_height_le hg 0 1
    have hhBound := abs_entry_le_of_height_le hh 0 0
    calc |(g 0 0 : ℝ) * h 0 1 - g 0 1 * h 0 0| ≤ |(g 0 0 : ℝ) * h 0 1| + |(g 0 1 : ℝ) * h 0 0| :=
          abs_sub _ _
      _ = |(g 0 0 : ℝ)| * |(h 0 1 : ℝ)| + |(g 0 1 : ℝ)| * |(h 0 0 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by gcongr
      _ = 2 * (H : ℝ) ^ 2 := by ring
  calc Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ Real.log (2 * (H : ℝ) ^ 2) :=
        Real.log_le_log (abs_pos.2 (by exact_mod_cast hNonzero)) hb
    _ = Real.log 2 + 2 * Real.log H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 1 + 2 * Real.log H := by linarith [Real.log_two_lt_d9]

theorem scaled_error_le_third {S δ Λ k R X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < k * R) (ha : k * R ≤ S) (hX : X ≤ 5000 * S ^ 3) :
    2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hLambdaPos4 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e : 2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) = 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) / Λ := by
    field_simp
  rw [e]
  apply div_scale_le_third hS hδ hΛ
  have hSDeltaGeOne : 1 ≤ S * δ := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have hc0 : 0 ≤ 4 * (k * R) / δ ^ 2 := by positivity
  have hc : 4 * (k * R) / δ ^ 2 ≤ 4 * S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ (S * δ) ^ 2 := one_le_pow₀ hSDeltaGeOne
    nlinarith
  have hb : 2 * (k * R) * X ≤ 10 ^ 4 * S ^ 4 := by
    have h1 : 2 * (k * R) * X ≤ 2 * (k * R) * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : 2 * (k * R) * (5000 * S ^ 3) ≤ 2 * S * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  calc 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) ≤ 10 ^ 4 * S ^ 4 * (4 * (k * R) / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hc0
    _ ≤ 10 ^ 4 * S ^ 4 * (4 * S ^ 3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * 10 ^ 4 * S ^ 7 := by ring
    _ ≤ 10 ^ 5 * S ^ 7 := by nlinarith [pow_pos hS0 7]

end RowRootEstimates

end ZeroEstimates
