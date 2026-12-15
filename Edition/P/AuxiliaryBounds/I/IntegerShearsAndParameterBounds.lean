/- Reading edition
Computes integer shear matrix entries and their action on projective points, establishes
compatible integer lifts, and derives logarithmic and polynomial bounds for auxiliary
parameters.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisCoordinateShifts

theorem lower_tail_factor_le_two_div_pow {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hXLower2 : 0 < X := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have hPowProductEq : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have hScaledNLe : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem cast_zmod_pow_val_eq_nat_cast {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem exists_bounded_shear_entry (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

theorem house_int_cast_eq_nat_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem integer_shear_entries (c : ℤ) : upperShear2 ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ upperShear2 ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    upperShear2 ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ upperShear2 ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [upperShear2]

theorem le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem shear_image_of_int_point_eq_zero {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    firstRowForm f (upperShear2 ((c : ℤ) : 𝓞 L)) (LocalModels.point2 (((c : K)) : OnePoint K)) = 0 := by
  simp [firstRowForm, upperShear2, LocalModels.point2]


theorem parameter_log_bounds {k radius12 R B T supportedSet baseCount multiplicity3 Hn hu basePoint6 : ℝ} (hk : 3 ≤ k) (hZeroOrOneLe : radius12 = 0 ∨ 1 ≤ radius12) (hRadiusLeR : radius12 ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (hHeightLeT : supportedSet ≤ T) (hCountNonneg4 : 0 ≤ baseCount) (hOneLeMult : 1 ≤ multiplicity3) (hcard : baseCount * multiplicity3 ≤ T)
    (hOneLeHn : 1 ≤ Hn) (hLogHnLe2 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (hCellDef : basePoint6 = (k + 2) * (R + B + T + 100)) :
    300 ≤ basePoint6 ∧ k * radius12 ≤ basePoint6 ∧ k * B ≤ basePoint6 ∧ B ≤ basePoint6 ∧ supportedSet ≤ basePoint6 ∧ 2 * R + 1 ≤ basePoint6 ∧ baseCount ≤ basePoint6 ∧
      Real.log (2 * Hn * k * radius12) ≤ basePoint6 ∧ 0 ≤ Real.log (2 * Hn * k * radius12) ∧
      Real.log (2 * (Hn + hu) * (k * radius12 + 1)) ≤ basePoint6 ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * radius12 + 1)) := by
  have hParamNonneg : 0 ≤ radius12 := by rcases hZeroOrOneLe with h | h <;> linarith
  have hRNonneg : 0 ≤ R := hParamNonneg.trans hRadiusLeR
  have hTNonneg : 0 ≤ T := by linarith
  have hKPos : 0 < k := by linarith
  have hOneLeK : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have hTotalEq : basePoint6 = k * A + 2 * A := by rw [hCellDef, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have hKLeKA : k ≤ k * A := le_mul_of_one_le_right hKPos.le (by linarith)
  have hALeKA : A ≤ k * A := le_mul_of_one_le_left (by linarith) hOneLeK
  have hKParamLeKA : k * radius12 ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) hKPos.le
  have hKBLeKA : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) hKPos.le
  have hTS : T ≤ basePoint6 := by linarith
  have hTermLeT : baseCount ≤ T := by
    have := le_mul_of_one_le_right hCountNonneg4 hOneLeMult
    linarith
  have hHnPos : 0 < Hn := by linarith
  have hKParamNonneg : 0 ≤ k * radius12 := mul_nonneg hKPos.le hParamNonneg
  have hX1 : 0 < k * radius12 + 1 := by linarith
  have hOneLeHnAddHu : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases hZeroOrOneLe with h0 | hOneLeBase3
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos hHnPos) hKPos).ne' (by linarith : (0 : ℝ) < radius12).ne',
        Real.log_mul (mul_pos two_pos hHnPos).ne' hKPos.ne', Real.log_mul two_ne_zero hHnPos.ne']
      have hLogKLeSubOne := Real.log_le_sub_one_of_pos hKPos
      have hLogLe37 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < radius12 by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases hZeroOrOneLe with h0 | hOneLeBase3
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hOneLeK) hOneLeBase3)
  · have hpos : 0 < 2 * (Hn + hu) * (k * radius12 + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * radius12 + 1) ≤ 4 * Hn * (k * radius12 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) hHnPos).ne' hX1.ne', Real.log_mul (by norm_num) hHnPos.ne']
    have hLogFourLeTwo : Real.log 4 ≤ 2 := by
      have hLogFour : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hLogLe37 := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem exists_int_cast_eq_reduction_and_embedding (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.primePowerReduction P n a ∧ ((s : ℤ) : algClosureZMod P) = w.ι P hP a := by
  refine ⟨(((w.reduction_exists P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.atBadPrimes P hP n a, w.prime_power_reduction_eq_of_mem hP]
  · rw [w.mapApply P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.reduction_exists P hP (m + 1) a).val : ℕ) : algClosureZMod P) =
        (((w.reduction_exists P hP 1 a).val : ℕ) : algClosureZMod P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.atBadPrimes P hP (m + 1) a]
        exact (cast_zmod_pow_val_eq_nat_cast (P : ℕ) (by omega) _).symm
    exact key n

theorem log_ceil_add_one_le {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem log_sup_nat_abs_add_one_le {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, hSupEqNatAbs⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [hSupEqNatAbs]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact hLogBound28 v

theorem mul_sq_mul_le_pow_four {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (hXLower2 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX hXLower2 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) hXLower2)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end GaloisCoordinateShifts

end ZeroEstimates.Field.Quantitative2
