/- Reading edition
Constructs nonnegative prime weights controlled by heights and combines adaptedness and
height estimates eventually below J⁴ to derive a lower bound for limit pairings against
truncated combination points.
-/

module

public import P.Auxiliary.S.ShearSupportWitnessAndLimits
public import P.Auxiliary.S.ScaledHeightAndPairingLimits
import P.Auxiliary.E.EvaluationBoundsAndFrobeniusTwists
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.C.ConeLimitPairingBasics

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace ScaledLimitSetup

theorem exists_prime_weights_pairing_lower {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} (hG : d.ValuationPairingLowerBound C) {k : ℕ} (hk : 2 ≤ k) (E : ArithmeticModel.IntegralSupportData A k)
    (off : E.IsAdapted (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.IsAdapted (discriminantSecondFactor (ℓ, 1)) → A.isFiniteBasic z' → LocalModels.IsIntegerStep z' ρ →
      MetricCone.norm2 (E.eval2 (discriminantSecondFactor (0, 1))).center2 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.eval2 (discriminantSecondFactor (0, 1))) * MetricCone.norm2 (E.eval2 (discriminantSecondFactor (0, 1))).center2 - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.eval2 (discriminantSecondFactor (ℓ, 1))) ((A.pl ℓ).nu2 z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ hRho3 fin int => ?_⟩
  simp only [discriminantSecondFactor, Int.cast_zero, Int.cast_one] at hRho3 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) hRho3 fin int
  have height_bound_of_offdiag := LocalModels.height_bound_of_offdiag A.mass E.toData2 hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := Filtration2.dist_truncation_le (A.pl ℓ).mass_eq_one z' ((k : ℝ≥0)⁻¹ • E.eval2 (0, 1))
  rw [Filtration2.truncation_smul] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at height_bound_of_offdiag
  linarith [mul_le_mul_of_nonneg_right short (MetricCone.normOf_nonneg (E.eval2 (0, 1)).center2)]

variable {R : GrowthScale} {S : FinitePlace2 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ShearSupportWitness Z α γ w k N a)

theorem isAdapted_off_of_ne {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).IsAdapted (discriminantSecondFactor (s, 1)) := by
  refine ⟨fun e => by simpa [discriminantSecondFactor] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).ratio_scalar_descends v (discriminantSecondFactor (s, 1)) = (s - N v : ℤ) := by
    simp [LocalModels.Data2.ratio_scalar_descends, (F.E i).cast, F.mappedLift, intMatrixCast, discriminantSecondFactor, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem eventually_height_sum_le_J4 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).degree2 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).degree2) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto GrowthScale.tendsto_scale_atTop).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((height_isBigO_J_sq F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.D_modularAction _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).degree2 : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := FiltrationApproximation.ceil_add_isBigO_J_tenth (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left _) 0
    refine .of_bound' ((eventually_le_of_isBigO_rpow (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [LocalModels.Data2.degree2, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).degree2)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).degree2 : ℝ) = (2 * F.H * (F.E i).degree2 : ℕ) := by norm_cast
    rw [F.H_eq_of_admissible, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine eventually_le_pow_succ_of_isBigO (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem pairing_lower_bound_limit (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.DegreeCompatible y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).eval2 (discriminantSecondFactor (0, 1))) : R.ForGenericSequence fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (discriminantSecondFactor (P i, 1))) →
      norm2 x₀ ^ 2 / k - dist (S.truncate2 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * norm2 x₀ ≤
        (S.stageFactor (.fin P)).busemannSlope x ((S.stageFactor (.fin P)).ν (S.truncate2 a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    exists_prime_weights_pairing_lower S.hA.localPairScore hk (F.E i) (by simpa [discriminantSecondFactor] using isAdapted_off_of_ne F (fun v => (hN v).ne') i)
  have small := R.eventually_primes_le_inv_sq τ₀ (.of_forall nonneg) ((eventually_height_sum_le_J4 F).mono fun i hi s => (sum i s).trans hi)
  refine ((GrowthScale.exists_prime_sequence_of_eventually small).conj2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, controlled_approx_of_same_point, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (norm2 x₀)) := hy₀.tendsto_scaled_norm.2.1
  have importedHeightGapProof := (FinitePlace2.DegreeCompatible.tendsto_dist_div_lam (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (FiltrationApproximation.tendsto_lambda_atTop S))
  have left := (((norm.pow 2).div_const k).sub (importedHeightGapProof.mul norm)).sub (tendsto_const_div_lam_sq S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_pairing_proj_div_lam_sq hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, eventually_le_of_isBigO_rpow hρ, FiltrationApproximation.eventually_one_le_J R] with i ⟨eq, hτ⟩ e e₀ h₁ hIndexJ
  have main := law i (ℓ i) (F.seq2 i) (ρ i) (isAdapted_off_of_ne F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hIndexJ two_ne_zero
  have degree_blockSum_ge := mul_le_mul_of_nonneg_right ((dist_triangle (F.seq2 i) (y' i) _).trans (add_le_add le_rfl (controlled_approx_of_same_point i)))
    (MetricCone.normOf_nonneg (y₀ i).center2)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := MetricCone.norm2 (y₀ i).center2 ^ 2 / k -
    (dist (F.seq2 i) (y' i) + 2) * MetricCone.norm2 (y₀ i).center2 - 2) (by linarith) (by positivity))
  ring

end ScaledLimitSetup
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
