/- Reading edition
Constructs, for each infinite rank distance with bounded growth, a CAT(0) model satisfying
the box estimates, using nonemptiness of cone limit data with a logarithmic comparison of
λᵢ².
-/

module
public import P.Auxiliary.H.HeightFunctionalBasicProperties
import P.Auxiliary.Z.ZeroHeightPointModel

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

private theorem lam_sq_le_log {u : ℕ → ℕ} (h : (Place2.inf u).withinBounds R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < (Place2.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.tendsto_log_div).1
  have hRestrictBound := R.hIndexJ.mono_left R.hU
  refine ⟨2 / (Place2.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.eventualGrowthBound,
    hRestrictBound.eventually_ge_atTop 1] with i hLogBound28 hLamLowerBound hIndexJ
  have hJPos : (0 : ℝ) < R.J i := by linarith
  have hDepthLtLog : (Place2.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ hJPos).1 hLogBound28
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJPos.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem coneLimitData_nonempty_pow_two : Nonempty (S.d.ConeLimitData R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.coneLimitData_nonempty R.U R.hU _ S.lam (S.tendsto_lambda_atTop.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem exists_inf_coneData (u : ℕ → ℕ) : ∃ v : S.CATZeroModel, (Place2.inf u).withinBounds R → v.BoxEstimates ∧ LaurentAndBoxEstimates u v := by
  by_cases h : (Place2.inf u).withinBounds R
  · obtain ⟨c, hc⟩ := lam_sq_le_log S h
    obtain ⟨P⟩ := S.d.coneLimitData_nonempty R.U R.hU u S.lam (S.tendsto_lambda_atTop.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, hIotaSpec, val⟩ := exists_centered_gram_embedding P
    exact ⟨zeroHeightModel P ι, fun _ => ⟨zeroHeightModel_boxEstimates hι hIotaSpec val, zeroHeightModel_superadditive hι val⟩⟩
  · obtain ⟨P⟩ := coneLimitData_nonempty_pow_two S
    exact ⟨zeroHeightModel P (exists_centered_gram_embedding P).choose, fun h' => absurd h' h⟩

end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
