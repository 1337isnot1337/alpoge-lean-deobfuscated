/- Reading edition
Sums horizontal lattice row counts to estimate the number of sector points below a linear
cutoff by the triangle’s area with linear error.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

namespace ArithmeticCore.Deduction2.sourceSectorPacking

private lemma sum_range_sub_index (Y : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (Y - i) = (n + 1) * Y - n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma int_interval_count_error_le_one (u v : ℝ) (h : u ≤ v) :
    |((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) - (v - u)| ≤ 1 := by
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  have h3 := Int.le_ceil u
  have h4 := Int.ceil_lt_add_one u
  have h5 : ⌈u⌉ < ⌊v⌋ + 2 := by
    have : (⌈u⌉ : ℝ) < ((⌊v⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hIccCardEq : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℤ) = ⌊v⌋ + 1 - ⌈u⌉ := Int.card_Icc_of_le _ _ (by omega)
  have h7 : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by
    rw [← hIccCardEq]; norm_cast
  rw [h7, abs_le]
  push_cast
  constructor <;> linarith

theorem sector_triangle_lattice_estimate : SectorTriangleLatticeEstimate := by
  intro α p q hα hp hpq
  set k := α / (p + q * α) with hk
  set c := (p + q * α) / (p * α) with hc
  have hKPos : 0 < k := div_pos hα hpq
  have hc0 : 0 < c := div_pos hpq (mul_pos hp hα)
  refine ⟨(k + 1) * (1 + c), fun R hR => ?_⟩
  set Y := k * R with hY
  have hYNonneg : 0 ≤ Y := by positivity
  set N := ⌊Y⌋₊ with hN
  set F : Finset (ℤ × ℤ) := (Finset.range (N + 1)).biUnion fun n =>
    (Finset.Icc ⌈(n : ℝ) / α⌉ ⌊(R - q * n) / p⌋).map
      ⟨fun x => (x, (n : ℤ)), fun a b h => by simpa using h⟩ with hF
  have hS : {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R} = ↑F := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hF, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hy : ((z.2.toNat : ℕ) : ℝ) = (z.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      refine ⟨z.2.toNat, Nat.lt_succ_of_le (Nat.le_floor ?_), z.1, ⟨Int.ceil_le.2 ?_,
        Int.le_floor.2 ?_⟩, Prod.ext rfl (Int.toNat_of_nonneg h0)⟩
      · rw [hy, hY, hk, div_mul_eq_mul_div, le_div_iff₀ hpq]
        have := mul_le_mul_of_nonneg_left h1 hp.le
        have := mul_le_mul_of_nonneg_left h2 hα.le
        nlinarith
      · rw [hy, div_le_iff₀ hα]; linarith
      · rw [hy, le_div_iff₀ hp]; linarith
    · rintro ⟨n, -, x, ⟨hx1, hx2⟩, rfl⟩
      have e1 := (div_le_iff₀ hα).1 (Int.ceil_le.1 hx1)
      have e2 := (le_div_iff₀ hp).1 (Int.le_floor.1 hx2)
      show 0 ≤ (n : ℤ) ∧ ((n : ℤ) : ℝ) ≤ α * (x : ℝ) ∧ p * (x : ℝ) + q * ((n : ℤ) : ℝ) ≤ R
      refine ⟨by positivity, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [hS, Set.ncard_coe_finset]
  refine ⟨F.finite_toSet, ?_⟩
  rw [hF, Finset.card_biUnion]
  swap
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_map] at hz hz'
    obtain ⟨x, -, rfl⟩ := hz
    obtain ⟨x', -, h⟩ := hz'
    have hba : (b : ℤ) = a := congrArg Prod.snd h
    exact hab (by exact_mod_cast hba.symm)
  simp only [Finset.card_map]
  push_cast
  have hRowCountApprox : ∀ n ∈ Finset.range (N + 1),
      |((Finset.Icc ⌈(n : ℝ) / α⌉ ⌊(R - q * n) / p⌋).card : ℝ) - c * (Y - n)| ≤ 1 := by
    intro n hn
    have hnLeY : (n : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans (Nat.floor_le hYNonneg)
    have hlen : (R - q * n) / p - n / α = c * (Y - n) := by
      rw [hc, hY, hk]; field_simp; ring
    rw [← hlen]
    refine int_interval_count_error_le_one _ _ ?_
    rw [← sub_nonneg, hlen]
    exact mul_nonneg hc0.le (sub_nonneg.2 hnLeY)
  have hA : |∑ n ∈ Finset.range (N + 1), ((Finset.Icc ⌈(n : ℝ) / α⌉ ⌊(R - q * n) / p⌋).card : ℝ) -
      ∑ n ∈ Finset.range (N + 1), c * (Y - n)| ≤ N + 1 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hRowCountApprox).trans ?_
    simp
  have hL : ∑ n ∈ Finset.range (N + 1), c * (Y - n) = c * ((N + 1) * Y - N * (N + 1) / 2) := by
    rw [← Finset.mul_sum, sum_range_sub_index]
  have hT : α * R ^ 2 / (2 * p * (p + q * α)) = c * Y ^ 2 / 2 := by
    rw [hc, hY, hk]; field_simp
  have hFracNonneg : 0 ≤ Y - N := sub_nonneg.2 (Nat.floor_le hYNonneg)
  have hFracLtOne : Y - N < 1 := by have := Nat.lt_floor_add_one Y; linarith
  have hSumIdentity : c * ((N + 1) * Y - N * (N + 1) / 2) - c * Y ^ 2 / 2 =
      c * (Y / 2 + ((Y - N) - (Y - N) ^ 2) / 2) := by ring
  have hFracQuadNonneg : 0 ≤ (Y - N) - (Y - N) ^ 2 := by nlinarith
  have hFracQuadLeOne : (Y - N) - (Y - N) ^ 2 ≤ 1 := by nlinarith
  have hNSuccLe : (N : ℝ) + 1 ≤ Y + 1 := by linarith
  have hYSuccLe : Y + 1 ≤ (k + 1) * R := by rw [hY]; nlinarith
  rw [hT]
  rw [hL] at hA
  have hB : 0 ≤ c * (Y / 2 + ((Y - N) - (Y - N) ^ 2) / 2) := by positivity
  have hC : c * (Y / 2 + ((Y - N) - (Y - N) ^ 2) / 2) ≤ c * (Y + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hD : (Y + 1) * (1 + c) ≤ (k + 1) * (1 + c) * R := by nlinarith
  rw [abs_le] at hA ⊢
  constructor <;> nlinarith

end ArithmeticCore.Deduction2.sourceSectorPacking
