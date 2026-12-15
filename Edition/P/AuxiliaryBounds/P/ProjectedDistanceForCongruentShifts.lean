/- Reading edition
Bounds the squared distance between projections of normalized support fibres at two
integer points congruent modulo a prime, using endomorphism orders and radius bounds.
-/

module

public import P.AuxiliaryBounds.F.FrobeniusDefectShiftSums
public import P.AuxiliaryBounds.I.IntegerFrobeniusDefectAveraging
public import P.AuxiliaryBounds.C.CongruentIntegerFiberDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem dist_nu_sq_le_of_congruent {k : ℕ} (D : LocalModels.Data2 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (hPDvdSub : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.IsAdapted ((u : ℚ), 1)) (hu' : D.IsAdapted ((u' : ℚ), 1)) :
    dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
        ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * filtrationDefect P D.supportFiltration (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := exists_progression_index_integral_le P D u hq (R₀ + 1)
  generalize hSEq6 : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize hIntegralEq6 : (∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← hIntegralEq6]
    exact MeasureTheory.integral_nonneg fun a => frobeniusEvaluationDefect_nonneg P _ _ _
  have hRadiusSumNonneg : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.IsAdapted ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((t : ℚ), 1)).center2))
        ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using hRadiusSumNonneg
    · rw [← hIntegralEq6]
      exact fiber_dist_sq_le_of_congruent P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← hSEq6]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 hPDvdSub
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have hDistTriangleRight := dist_triangle_right ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
    ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2))
    ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2))
  have hDistUNonneg := dist_nonneg (x := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
    (y := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2))
  have ha0 := dist_nonneg (x := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
    (y := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2))
  have hDistUPrimeNonneg := dist_nonneg (x := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2))
    (y := (A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2))
  generalize dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
    ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2)) = d at hDistTriangleRight hDistUNonneg ⊢
  generalize dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
    ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2)) = a at hDistTriangleRight ha ha0
  generalize dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2))
    ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2)) = b at hDistTriangleRight hb hDistUPrimeNonneg
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hDistUNonneg hDistTriangleRight 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have hDParamLeKR : (D.degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast totalRadius_le_mul D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.degree2 + 2 * ((R₀ + 1 : ℕ) : ℝ) * filtrationDefect P D.supportFiltration (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.degree2 + 2 * ((R₀ + 1 : ℕ) : ℝ) * filtrationDefect P D.supportFiltration (u : ZMod P) q) / q) / k =
      8 * q * (D.degree2 / k) + 4 * (R₀ + 1) * filtrationDefect P D.supportFiltration (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.degree2 : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ hKPos]; linarith
  have h4 : 8 * (q : ℝ) * (D.degree2 / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end ZeroEstimates
