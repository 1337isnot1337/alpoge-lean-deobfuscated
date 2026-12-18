/- Reading edition
Constructs a multiplicative filtration on a fraction field by bounding numerator weights
after clearing denominator powers and proves monotonicity under a denominator weight
bound.
-/

import P.Arithmetic.F.ForwardChainVanishingData

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.SplitGadget

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem one_mem_weightAtMost_zero : (1 : UniformCoordPolynomial K n ι) ∈ weightAtMost p (fun _ : ι => n) K 1 0 := by
  simpa using pow_mem_weight_le (p := p) (zero_mem (weightAtMost p (fun _ : ι => n) K 1 0)) 0

def denominatorFiltration2 (d : UniformCoordPolynomial K n ι) (hd : d ≠ 0) (lam : ℝ) : WittAuxiliary.Filtration2 (FractionRing (UniformCoordPolynomial K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ weightAtMost p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (UniformCoordPolynomial K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using one_mem_weightAtMost_zero (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (UniformCoordPolynomial K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mul_mem_weightAtMost hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem denominatorFiltration_monotone2 (d : UniformCoordPolynomial K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ weightAtMost p (fun _ : ι => n) K 1 lam) : Monotone (denominatorFiltration2 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (UniformCoordPolynomial K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mul_mem_weightAtMost (pow_mem_weight_le hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem hasClearedWittInverseWeightBound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    HasClearedWittInverseWeightBound p K n := by
  intro ι c placeDividesInt hn hD0 hDegBound E hE j hj
  have : CharP (FractionRing (UniformCoordPolynomial K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (UniformCoordPolynomial K n ι))).injective p
  set d : FractionRing (UniformCoordPolynomial K n ι) := algebraMap _ _ (placeDividesInt.coeff 0) with hdDef
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with hLamDef2
  have hCoeffMem : ∀ i < n, placeDividesInt.coeff i ∈ weightAtMost p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := hDegBound i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [hLamDef2, pow_succ]; ring] at this
    exact this
  have hc0 : placeDividesInt.coeff 0 ∈ weightAtMost p (fun _ : ι => n) K 1 lam := by simpa using hCoeffMem 0 hn
  have hm := denominatorFiltration_monotone2 (p := p) (placeDividesInt.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (UniformCoordPolynomial K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) placeDividesInt with hXDef2
  have hXCoeff : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (placeDividesInt.coeff i) := fun i => by
    rw [hXDef2, WittAuxiliary.teichmuller_mul_coeff2, WittVector.map_coeff]
  have hXCoeffZero : X.coeff 0 = 1 := by rw [hXCoeff, pow_zero, pow_one, ← hdDef, inv_mul_cancel₀ hd]
  have hXR : WittAuxiliary.WittFilteredShifted (denominatorFiltration2 (p := p) (placeDividesInt.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using one_mem_weightAtMost_zero (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [hXCoeffZero]; simp
    · refine ⟨placeDividesInt.coeff 0 ^ (k * p ^ (k + 1)) * placeDividesInt.coeff (k + 1), ?_, ?_⟩
      · have := mul_mem_weightAtMost (pow_mem_weight_le hc0 (k * p ^ (k + 1))) (hCoeffMem (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hXCoeff,
          ← hdDef, map_mul, map_pow, ← hdDef, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (placeDividesInt.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (placeDividesInt.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (WittAuxiliary.WittFilteredShifted.pow hm hXR (p ^ m - 1)).toI hm
  have hEXTeich : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [hXDef2, mul_comm E, mul_assoc, hE, mul_one]
  have hTruncEq : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := WittAuxiliary.truncate_pow_p_pow_eq_one (m := m) hXCoeffZero
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have hXPowSplit : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [hXPowSplit, ← mul_assoc, hEXTeich]
  have hECoeff : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) hTruncEq
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittAuxiliary.teichmuller_mul_coeff2] at this
    exact this
  obtain ⟨B, hB, hYjSpec⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hB a ha).trans ?_
    rw [hLamDef2]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [hECoeff, ← hYjSpec, map_pow, ← hdDef,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
