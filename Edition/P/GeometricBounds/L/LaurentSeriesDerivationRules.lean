/- Reading edition
Constructs a complex derivation on Laurent series, proves product and polynomial chain
rules, and establishes nonvanishing criteria using series orders.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance

private theorem coeff_shift_derivation (f : ℂ⸨X⸩) (n : ℤ) : (laurentDerivative f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem deriv_of_power_series (F : PowerSeries ℂ) :
    laurentDerivative (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [coeff_shift_derivation, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem shift_derivation_single_mul (m : ℤ) (h : ℂ⸨X⸩) :
    laurentDerivative (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * laurentDerivative h := by
  ext n
  simp only [HahnSeries.coeff_add, coeff_shift_derivation, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem single_add_one_eq_single_mul_single (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem derivative_mul6 (f g : ℂ⸨X⸩) : laurentDerivative (f * g) = laurentDerivative f * g + f * laurentDerivative g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : laurentDerivative (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      laurentDerivative (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * laurentDerivative (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, deriv_of_power_series, deriv_of_power_series, deriv_of_power_series, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [single_add_one_eq_single_mul_single]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, shift_derivation_single_mul, shift_derivation_single_mul, shift_derivation_single_mul, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← single_add_one_eq_single_mul_single]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← single_add_one_eq_single_mul_single]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    single_add_one_eq_single_mul_single a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    single_add_one_eq_single_mul_single b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem deriv_algebraMap_eq_zero (c : ℂ) : laurentDerivative (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [coeff_shift_derivation, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def laurentDerivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := laurentDerivative
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, derivative_mul6, deriv_algebraMap_eq_zero, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (laurentDerivative 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), deriv_algebraMap_eq_zero]
  leibniz' f g := by
    change laurentDerivative (f * g) = f • laurentDerivative g + g • laurentDerivative f
    rw [derivative_mul6, smul_eq_mul, smul_eq_mul]; ring

theorem laurent_derivation_apply (f : ℂ⸨X⸩) : laurentDerivation f = laurentDerivative f := rfl

theorem shift_derivation_aeval (P : ℂ[X]) (y : ℂ⸨X⸩) : laurentDerivative (aeval y P) = aeval y (derivative P) * laurentDerivative y := by
  rw [← laurent_derivation_apply, Derivation.map_aeval, smul_eq_mul, laurent_derivation_apply]

theorem shift_derivation_ne_zero_of_order_ne_zero {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : laurentDerivative f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [coeff_shift_derivation, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem aeval_ne_zero_of_order_neg {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hQuotNeZero5 : p /ₘ (X - C r) ≠ 0 := by
      intro hQuotNeZero5; rw [hQuotNeZero5, mul_zero] at hq; exact hp hq.symm
    have hDivDeg : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) hQuotNeZero5
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih hQuotNeZero5 hDivDeg)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance
