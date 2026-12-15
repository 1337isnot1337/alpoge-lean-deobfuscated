/- Reading edition
Bounds the Busemann-based pairing by distance times a norm and shows it scales linearly.
Also proves ratio limits along an ultrafilter, admissibility with degree bounds from
heights, and centered-midpoint distance estimates.
-/

module

public import P.Auxiliary.B.BoundedRangeApproximationOfPieces
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.H.HeightModelPairingDefect

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2 FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x heightIdx z : S.X} {y : ℕ → S.A.M.F} {T : S.SubmoduleSequence}
theorem basePairing_sub_le_dist_mul_norm (x x' z : S.X) : S.basePairing x z - S.basePairing x' z ≤ dist x x' * EffectiveMixedShimuraModelForm.norm2 z :=
  S.exists_geometric_base_change.busemann _ z inf_u0_withinBounds_and_depth.1 ▸ S.exists_geometric_base_change.pairing_sub_le_dist_mul inf_u0_withinBounds_and_depth.1 x x' (S.exists_geometric_base_change.ν (P₀ R) z)

theorem basePairing_smul_left (t : ℝ≥0) (x z : S.X) : S.basePairing (t • x) z = t * S.basePairing x z :=
  S.exists_geometric_base_change.busemann_smul_shift _ t x _ inf_u0_withinBounds_and_depth.1

theorem tendsto_sequence {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (FiltrationApproximation.tendsto_div_lambda_of_bounded S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [FiltrationApproximation.eventually_one_le_lam S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem admissible_and_degree_bound_of_height (h : S.IsAdmissibleExtension y) {ϱ : ℝ} (hGammaLe10 : 0 < ϱ) (word : ∀ i, S.A.Generated (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.AdmissibleSubspaceSequence T ∧ -(ϱ * S.degree4 T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (FiltrationApproximation.eventually_one_le_lam S).and (FiltrationApproximation.eventually_one_le_J R)
  have tm : S.AdmissibleSubspaceSequence T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, hIndexJ⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ hGammaLe10] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_normalized_degree.const_mul ϱ).neg h.tendsto_height_and_nonneg.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, hIndexJ⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem dist_centeredMid_step_le {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.DegreeCompatible (fun i => centeredMid (a i) (k i) (y i)) heightIdx.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.AdmissibleSubspaceSequence fun i => (y i).step (j i)) :
    dist heightIdx (ϱ • S.valClosure fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.weightLevelSet fun i => (y i).step (a i)) -
        val (S.weightLevelSet fun i => (y i).step (a i + k i))) := by
  have hStepSub := ((S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero fun i => (y i).step (a i)).sub
    (S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((tendsto_sequence hk).mul hStepSub).add (FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (tendsto_centered_dist_smul hm tm.shiftedIndicator_represents ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [FiltrationApproximation.eventually_one_le_lam S] with i hl
  have hb := dist_centeredMid_indicator_le (a i) (k i) (y i) (FiltrationApproximation.mass_eq_one _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [shiftedIndicator, Filtration2.truncation_translate (FiltrationApproximation.mass_eq_one _), Filtration2.truncation_smul, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
