/- Reading edition
Bounds the logarithm of the weighted simplex cardinality by κ(m+1) times log N plus terms
linear in m and log(κm), for a bounded injective set of integer vectors.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.CardinalityLog

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter

theorem log_card_weighted_simplex_le (cSize2 : ℕ) {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (hMatrixDef : isBoundedInjectiveSet cSize2 𝓔 N) :
    Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) := by
  obtain ⟨embedding, hinj, hEmbeddingSpec⟩ := hMatrixDef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeKappa : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hOneLeKappaMulM : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneLeKappa hm1
  have hSmallColsNonneg : (0 : ℝ) ≤ cSize2 := Nat.cast_nonneg cSize2
  set B : ℝ := (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 with hSumEq17
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with hBEqSmul
  have hbNonneg : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have hbCastLeB : (b : ℝ) ≤ B := Int.floor_le B
  have hbCastNonneg : (0 : ℝ) ≤ b := by exact_mod_cast hbNonneg
  let T : Finset (CoordIndex2 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, gridLiftInt 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (hEmbeddingSpec x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(gridLiftInt 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (weightedSimplex 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨gridLiftInt 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have hTCard : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [hTCard, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (weightedSimplex 𝓔 N) := by
    have : Nonempty (weightedSimplex 𝓔 N) := by
      obtain ⟨e, he⟩ := embedding
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have hLogCardUpper : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have hBLeProduct : B ≤ (N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2 := by
    rw [hSumEq17]
    gcongr <;> linarith
  have hOneLeProduct : (1 : ℝ) ≤ (N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2 := by
    have h1 : (1 : ℝ) ≤ ((cSize2 : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ cSize2 := one_le_pow₀ hOneLeKappaMulM
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hNCastNeZero : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hSmallColsSuccPowNeZero : ((cSize2 : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ cSize2 ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hLogTripleProductEq : Real.log (3 * ((N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2)) =
      Real.log 3 + Real.log N + m * Real.log ((cSize2 : ℝ) + 1) + cSize2 * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2) =
        3 * (N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2 := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) hNCastNeZero) hSmallColsSuccPowNeZero) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) hNCastNeZero) hSmallColsSuccPowNeZero, Real.log_mul (by norm_num) hNCastNeZero,
      Real.log_pow, Real.log_pow]
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hLogSmallColsSuccLe : Real.log ((cSize2 : ℝ) + 1) ≤ cSize2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (cSize2 : ℝ) + 1)
    linarith
  have hLogKappaMulMNonneg : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg hOneLeKappaMulM
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((cSize2 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ cSize2)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hMLogSmallColsSuccLe : (m : ℝ) * Real.log ((cSize2 : ℝ) + 1) ≤ m * cSize2 :=
      mul_le_mul_of_nonneg_left hLogSmallColsSuccLe (by linarith)
    rw [hLogTripleProductEq] at h3
    nlinarith [hMLogSmallColsSuccLe, h3, hLogThreeLeTwo, hm1, hLogKappaMulMNonneg]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := hLogCardUpper
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end ZetaTheory.Base.CardinalityLog
