/- Reading edition
Combines degree bounds with prime-indexed weights τ0 to prove a lower bound on local
pairings for generic fibres, and assembles a uniform eventual statement for all
off-diagonal integer points.
-/

module
public import P.Auxiliary.S.ShearSupportWitnessConstruction
public import P.Auxiliary.L.LocalPairingLimitsGeneric
import P.Auxiliary.G.GenericFiberFrobeniusScaling
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.D.DepthRescalingAndBusemannContinuity

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Sieve2
theorem exists_prime_weights_pairing_lower {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} (hG : d.ValuationPairingLowerBound C) {k : ℕ} (hk : 2 ≤ k)
    (E : ArithmeticModel.IntegralSupportData A k) (off : E.IsAdapted (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.IsAdapted (intPairToRat (ℓ, 1)) → A.isFiniteBasic z' → LocalModels.IsIntegerStep z' ρ →
      MetricCone.norm2 (E.eval2 (intPairToRat (0, 1))).center2 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))) * MetricCone.norm2 (E.eval2 (intPairToRat (0, 1))).center2 -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.eval2 (intPairToRat (ℓ, 1))) ((A.pl ℓ).nu2 z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [intPairToRat] using hoff) hz hρ
  have hct := LocalModels.height_bound_of_offdiag A.mass E.toData2 hk 1 (by simp) (by simpa [intPairToRat] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := Filtration2.dist_truncation_le (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1)))
  rw [Filtration2.truncation_smul] at hd
  simp only [padicValInt_self, intPairToRat, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (MetricCone.normOf_nonneg (E.eval2 (0, 1)).center2)]

variable {R : GrowthScale} {S : FinitePlace2 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ShearSupportWitness Z α γ w k N a)

theorem isAdapted_off_of_ne {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).IsAdapted (intPairToRat (s, 1)) := by
  refine ⟨by simp [intPairToRat], fun v h => hs v ?_⟩
  simp [LocalModels.Data2.ratio_scalar_descends, (F.E i).cast, F.mappedLift, intPairToRat, intMatrixCast] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem eventually_height_sum_le_J4 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).degree2 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).degree2) ≤ R.J i ^ 4 := by
  have hIndexJ := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (GrowthScale.tendsto_scale_atTop (R := R))
  have rr := eventually_le_of_isBigO_rpow (((FiltrationApproximation.ceil_add_isBigO_J_tenth (fun _ => by positivity)
    ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine eventually_le_pow_succ_of_isBigO ((IsBigO.fun_sum fun v _ => (height_isBigO_J_sq ?_).trans hIndexJ).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.modularAction (F.g v)).1.1
  filter_upwards [rr, FiltrationApproximation.eventually_one_le_J R] with i hr hIndexJ
  have e : ((F.E i).degree2 : ℝ) ≤ R.J i := by simpa [LocalModels.Data2.degree2, F.range] using hr
  have hLogNonneg := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).degree2); push_cast at hLogNonneg
  have l1 : Real.log (2 * (F.E i).H * (F.E i).degree2) ≤ 2 * F.H * R.J i := by
    rw [F.H_eq_map_weight]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg hLogNonneg, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 hLogNonneg (by positivity)]

theorem pairing_lower_bound_limit (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.DegreeCompatible y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).eval2 (intPairToRat (0, 1))) :
    R.ForGenericSequence fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (P i, 1))) →
      norm2 x₀ ^ 2 / k - dist (S.truncate2 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * norm2 x₀ ≤
        (S.stageFactor (.fin P)).busemannSlope x ((S.stageFactor (.fin P)).ν (S.truncate2 a (S.K Z w))) := by
  choose τ hTauNonneg hTauLe5 hRatioLe using fun i => exists_prime_weights_pairing_lower S.hA.localPairScore hk (F.E i)
    (by simpa [intPairToRat] using isAdapted_off_of_ne F (fun v => (hN v).ne') i)
  have small := R.eventually_primes_le_inv_sq τ (.of_forall hTauNonneg) (by
    filter_upwards [eventually_height_sum_le_J4 F] with i hi s using (hTauLe5 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, hDist, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have hY0Prop := hy₀.tendsto_scaled_norm.2.1
  have hTendsto : Tendsto (fun i => dist (F.seq2 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.truncate2 a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.tendsto_dist_ultraproduct hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (hDist i)) (by simp))
    (tendsto_const_nhds.div_atTop (FiltrationApproximation.tendsto_lambda_atTop S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((GrowthScale.exists_prime_sequence_of_eventually small).conj2 GrowthScale.generic_finite_withinBounds).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy hY => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := hTauNonneg i (ℓ i); positivity) ?_
      (tendsto_const_div_lam_sq S 2)
    filter_upwards [hℓ, eventually_le_of_isBigO_rpow hρ, FiltrationApproximation.eventually_one_le_J R] with i hi hNodes hIndexJ
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [hTauNonneg i (ℓ i), mul_le_mul hNodes hi.2 (hTauNonneg i (ℓ i)) (by linarith)]
  have left := (((hY0Prop.pow 2).div_const (k : ℝ)).sub (hTendsto.mul hY0Prop)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_pairing_proj_div_lam_sq hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, hY, e₀] with i hi hyi he
  have := hRatioLe i (ℓ i) (F.seq2 i) (ρ i)
    (isAdapted_off_of_ne F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Sieve2
