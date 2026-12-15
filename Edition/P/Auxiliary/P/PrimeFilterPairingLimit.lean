/- Reading edition
Passes eventual pairing and distance inequalities along the prime filter to the limit,
with ε eliminated, giving pairing and scaled distance bounds for limiting vectors, plus
convergence of normalized masses.
-/

module
public import P.Auxiliary.C.ControlledApproximationOfReductions
import P.Auxiliary.S.ShearMatricesAndModularReduction
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
variable {R : GrowthScale} {S : FinitePlace2 R} {k : ℕ} {x z : S.X} {u h w : S.PrimeFiltrationFamily} {δ μ : ℕ × Nat.Primes → ℝ} {hTLeL m : ℝ}

private theorem limit_gram_and_dist_with_error (hk : 0 < k) (hx : S.IntegralChangeOfBasis x u) (hz : S.IntegralChangeOfBasis z w)
    (controlled_approx_of_same_point : ∀ᶠ p in R.indexedPrimeFilter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.indexedPrimeFilter (𝓝 (k * hTLeL)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 m))
    (norm : ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (h p) ≤ k * MetricCone.norm2 (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.indexedPrimeFilter, k * MetricCone.norm2 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.pairing2 (h p) (w p)) :
    k * norm2 z ^ 2 - (m + ε) - k * hTLeL * norm2 z ≤ pairing2 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ hTLeL + √(2 * (m + ε) / k) := by
  have pos : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 :=
    ((FiltrationApproximation.tendsto_lambda_atTop S).comp R.tendsto_fst_primesFilter).eventually_gt_atTop 0
  have hzProp := hz.tendsto_scaled_norm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((hzProp.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (hzProp.mul hδ))
    have key : ∀ᶠ p in R.indexedPrimeFilter, (k : ℝ) * (MetricCone.norm2 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        MetricCone.norm2 (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ MetricCone.pairing2 (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, controlled_approx_of_same_point, c2] with p hp hn hc
      have hDistLe := MetricCone.inner_sub_le_norm_mul_dist (w p) (h p) (u p)
      rw [MetricCone.inner_comm (w p), MetricCone.inner_comm (w p), dist_comm] at hDistLe
      have hMulLe := mul_le_mul_of_nonneg_left hn (MetricCone.normOf_nonneg (w p))
      have e : (k : ℝ) * (MetricCone.norm2 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          MetricCone.norm2 (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * MetricCone.norm2 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - MetricCone.norm2 (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.tendsto_scaled_inner hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_dist_ultraproduct hz) high ?_
    filter_upwards [pos, controlled_approx_of_same_point, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [MetricCone.dist_smul_smul, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_left2, inv, le_div_iff₀ hk']
      have h0 := MetricCone.normOf_nonneg (h p)
      have hsq : MetricCone.norm2 (h p) ^ 2 ≤ (k * MetricCone.norm2 (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * MetricCone.norm2 (h p)) ^ 2 * k = MetricCone.norm2 (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * MetricCone.pairing2 (h p) (w p) * k = MetricCone.pairing2 (h p) (w p) := by field_simp
      have : MetricCone.norm2 (h p) ^ 2 / k ≤ k * MetricCone.norm2 (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have hTriangle := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right hTriangle hp.le

theorem exists_extension_preserving_asymp (hk : 0 < k) (hx : S.IntegralChangeOfBasis x u) (hz : S.IntegralChangeOfBasis z w) (controlled_approx_of_same_point : ∀ᶠ p in R.indexedPrimeFilter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.indexedPrimeFilter (𝓝 (k * hTLeL)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 m))
    (norm : ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (h p) ≤ k * MetricCone.norm2 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter,
      k * MetricCone.norm2 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.pairing2 (h p) (w p)) :
    k * norm2 z ^ 2 - m - k * hTLeL * norm2 z ≤ pairing2 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ hTLeL + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (limit_gram_and_dist_with_error hk hx hz controlled_approx_of_same_point hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => hTLeL + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (hTLeL + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => hTLeL + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (limit_gram_and_dist_with_error hk hx hz controlled_approx_of_same_point hδ hμ norm (c2 ε hε)).2)

theorem tendsto_mass (S : FinitePlace2 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => mass2 R.n (S.numerator p.1) a / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 (mass2 R.n S.κ a)) := by
  have lim := S.tendstoKappa.comp R.tendsto_fst_primesFilter
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [mass2, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
