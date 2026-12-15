/- Reading edition
Rounds bounded measurable profiles γ to the geometric ceiling μ·pⁿ in [γ, p·γ), and proves
exact formulas and bounds for the rounded profile and its excess and deficit relative to
(p+1)γ/2.
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
import P.Auxiliary.G.GeometricScaleExponentSelection

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GaloisWeightFamily
variable {p : ℕ}

theorem indicator_measurable_bddAbove (γ : GaloisWeightFamily (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : GaloisWeightFamily (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : GaloisWeightFamily (p := p) := ⟨_, indicator_measurable_bddAbove γ hA⟩
theorem toNNReal_measurable_bddAbove : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

protected def id2 : GaloisWeightFamily (p := p) := ⟨_, toNNReal_measurable_bddAbove⟩
def weightLevelSet (γ : GaloisWeightFamily (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSet_weight_level (γ : GaloisWeightFamily (p := p)) (n : ℤ) : MeasurableSet (γ.weightLevelSet n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt_prime_cast2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem geometricCeil_bounds_strict (ht : 0 < t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ < p * t := by
  rw [geometricCeil, ite_eq_right ht.ne']
  exact AdmissibleWindow.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ

theorem geometricCeil_bounds (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [geometricCeil]
  · exact (geometricCeil_bounds_strict ht hμ).imp_right le_of_lt

theorem geometricCeil_eq_of_bounds (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    geometricCeil p t μ = μ * (p : ℝ) ^ n := by
  rw [geometricCeil, ite_eq_right ht.ne', AdmissibleWindow.unique2 one_lt_prime_cast2 hμ (AdmissibleWindow.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ) h]

theorem geometricCeil_idempotent (ht : 0 < t) (hμ : 0 < μ) : geometricCeil p (geometricCeil p t μ) μ = geometricCeil p t μ := by
  have hc := ht.trans_le (geometricCeil_bounds_strict (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, geometricCeil p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact geometricCeil_eq_of_bounds hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc one_lt_prime_cast2⟩

theorem geometricCeil_eq_or_mul {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    geometricCeil p t' μ = geometricCeil p t μ ∨ geometricCeil p t' μ = p * geometricCeil p t μ := by
  have hw := geometricCeil_bounds_strict (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (one_lt_prime_cast2 (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, geometricCeil p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (geometricCeil_eq_of_bounds (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((geometricCeil_eq_of_bounds (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : GaloisWeightFamily (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem le_geometric_ceil_and_le_mul : (γ.1 μ : ℝ) ≤ geometricCeil p (γ.1 μ) μ ∧ geometricCeil p (γ.1 μ) μ ≤ p * γ.1 μ :=
  geometricCeil_bounds (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem coe_rounded_profile : (γ.roundedProfile.1 μ : ℝ) = geometricCeil p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (le_geometric_ceil_and_le_mul γ hμ).1)

theorem le_rounded_profile : γ.1 μ ≤ γ.roundedProfile.1 μ :=
  NNReal.coe_le_coe.1 ((le_geometric_ceil_and_le_mul γ hμ).1.trans_eq (coe_rounded_profile γ hμ).symm)

theorem eventually_ceil_mul_lambda_le : γ.roundedProfile.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [coe_rounded_profile γ hμ] using (le_geometric_ceil_and_le_mul γ hμ).2

theorem rounded_eq_zero_or_geometric : γ.roundedProfile.1 μ = 0 ∨ ∃ n : ℤ, γ.roundedProfile.1 μ = μ * (p : ℝ) ^ n := by
  have e := coe_rounded_profile γ hμ
  unfold geometricCeil at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem coe_rounding_excess : (γ.extendedProfile3.1 μ : ℝ) = max (geometricCeil p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.roundedProfile.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile γ hμ]
  congr 1; push_cast; ring

theorem coe_rounding_deficit : (γ.roundingDeficit.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.roundedProfile.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile γ hμ]
  congr 1; push_cast; ring

theorem rounding_deficit_sub_excess : (γ.roundingDeficit.1 μ - γ.extendedProfile3.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ := by
  rw [coe_rounding_deficit γ hμ, coe_rounding_excess γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem rounding_deficit_mul_excess_eq_zero (μ : ℝ) : γ.roundingDeficit.1 μ * γ.extendedProfile3.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.roundedProfile.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem rounding_excess_add_deficit_sq :
    (γ.extendedProfile3.1 μ + γ.roundingDeficit.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.roundingDeficit.1 μ * γ.extendedProfile3.1 μ : ℝ) = 0 := by exact_mod_cast rounding_deficit_mul_excess_eq_zero γ μ
  rw [← rounding_deficit_sub_excess γ hμ]
  linear_combination 4 * h

theorem rounding_balance_identity : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.extendedProfile3.1 μ = 2 * γ.roundedProfile.1 μ + 2 * γ.roundingDeficit.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [rounding_deficit_sub_excess γ hμ, coe_rounded_profile γ hμ]

omit hμ in
theorem twice_excess_le_mul_rounded (μ : ℝ) : 2 * γ.extendedProfile3.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundedProfile.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem twice_deficit_le_mul_rounded : 2 * γ.roundingDeficit.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundedProfile.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [coe_rounding_deficit γ hμ, coe_rounded_profile γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (le_geometric_ceil_and_le_mul γ hμ).1
  split_ifs <;> nlinarith [(le_geometric_ceil_and_le_mul γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end AuxiliaryTheory.PrimeCoordinates.GaloisWeightFamily
