/- Reading edition
Factors the unrestricted chart weight series into geometric series and constructs a
positive parameter below one giving the required normalization and finite nonzero mass.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirementsPart2
public import Q.SpecialSubvarieties.G.GeometricSumAndMassRatioInequalities

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open scoped ENNReal

theorem weight_series_eq (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    chartWeightSeries p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ chartVariableWeight p v)⁻¹ := by
  rw [← WittAuxiliary.tsum_prod_pow_eq_prod_inv]
  unfold chartWeightSeries
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem chart_weight_series_ne_zero_ne_top (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    chartWeightSeries p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      chartWeightSeries p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [weight_series_eq]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : chartVariableWeight p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def halfRoot (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem half_root_pow {N : ℕ} (hN : N ≠ 0) : halfRoot N ^ N = 2⁻¹ := by
  unfold halfRoot
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem half_root_pos (N : ℕ) : 0 < halfRoot N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem half_root_lt_one {N : ℕ} (hN : N ≠ 0) : halfRoot N < 1 := by
  by_contra h
  have h1 : 1 ≤ halfRoot N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [half_root_pow hN] at h1
  exact absurd h1 (by norm_num)

end ArithmeticCore.UniformSelection.AuxVar

theorem ArithmeticCore.UniformSelection.AuxVar.chart_weight_normalization : ∀ (p : ℕ) [Fact p.Prime], ArithmeticCore.UniformSelection.AuxVar.ChartWeightNormalization p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := ArithmeticCore.UniformSelection.AuxVar.half_root_lt_one hN
  exact ⟨_, ArithmeticCore.UniformSelection.AuxVar.half_root_pos _, hx, ArithmeticCore.UniformSelection.AuxVar.half_root_pow hN,
    ArithmeticCore.UniformSelection.AuxVar.chart_weight_series_ne_zero_ne_top p hx⟩
