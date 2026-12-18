/- Reading edition
Turns big-O bounds into eventual power bounds, including λ² ≤ J, and bounds admissible heights by
O(J²). At admissible finite places, local pairings divided by λ² tend to Busemann slopes. Gives
generic superadditivity and, with box laws and uniform residues, zero defect on range (S.K Z).
-/

module

public import P.Auxiliary.L.LevelWitnessModelInstance
public import P.Auxiliary.G.GenericPrimeSequenceQuantifier
public import P.Auxiliary.S.SuperadditivityAndShearInvariance
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.S.SquarefreeReductionToPrimes

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
namespace ScaledLimitSetup
variable {R : GrowthScale} (S : AdmissibleModelData R) {f : ℕ → ℝ}

theorem eventually_le_pow_succ_of_isBigO {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop C, FiltrationApproximation.eventually_one_le_J R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem eventually_le_of_isBigO_rpow (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have hEventuallyPowGe := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (GrowthScale.tendsto_scale_atTop (R := R))).eventually_ge_atTop C
  filter_upwards [hC, hEventuallyPowGe, FiltrationApproximation.eventually_one_le_J R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem eventually_lam_sq_le_J : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.eventualGrowthBound, FiltrationApproximation.eventually_one_le_J R] with i hi hOneLeJ
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hOneLeJ (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem height_isBigO_J_sq {y} (h : S.IsAdmissibleSeq y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_lam_sq_le_J S, FiltrationApproximation.eventually_one_le_J R] with i hi hOneLeJ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_const_div_lam_sq (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (FiltrationApproximation.tendsto_lambda_atTop S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_pairing2 (hP : (Place2.fin P).IsAdmissiblePlace R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.IsAdmissibleRep y x.1) {n}
    (hn : S.IsBoundedVolumeZeroFamily P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.coneAtPlace (.fin P)).busemannSlope x (S.point2 P n))) := by
  refine ((S.finite_stage_factor_spec hP).weighted_sum_tendsto x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, AdmissibleModelData.primeSupport_prime, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendsto_pairing_proj_div_lam_sq (hP : (Place2.fin P).IsAdmissiblePlace R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.IsAdmissibleRep y x.1)
    (hy' : S.IsAdmissibleRep y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).centeredLift (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.coneAtPlace (.fin P)).busemannSlope x ((S.coneAtPlace (.fin P)).ν z))) := by
  obtain ⟨witness, e⟩ := (S.finite_stage_factor_spec hP).nu_family_spec z y' hy'
  rw [e]
  refine (tendsto_pairing2 hP hℓ hy witness).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem pairing_superadditive_eventually (x z : S.X) : R.ForGenericSequence fun P => S.heightModel.pairingSuperadditive (.fin P) x z := by
  have hy := S.rep_spec2 x
  have hy' := S.rep_spec2 z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', hRhoPrime, hRhoPrimeAux⟩ := hy'.1.range
  have both : ∀ i, LocalModels.IsIntegerStep (S.rep x i) (ρ i + ρ' i + 1) ∧ LocalModels.IsIntegerStep (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (hRhoPrime i).mono (by omega)⟩
  have small := AdmissibleModelData.eventually_reduction_box_error_le (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [eventually_le_of_isBigO_rpow ((hρ.add hRhoPrimeAux).add (FiltrationApproximation.const_isBigO_J_tenth R 1)), eventually_le_pow_succ_of_isBigO (height_isBigO_J_sq hy.1),
      eventually_le_pow_succ_of_isBigO (height_isBigO_J_sq hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((GrowthScale.exists_prime_sequence_of_eventually small).and2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finite_stage_factor_spec hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_pairing2 hP eq hy hn).add (tendsto_pairing2 hP eq hy' hn)).sub (tendsto_const_div_lam_sq S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_pairing2 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, FiltrationApproximation.eventually_one_le_J R] with i hi hOneLeJ
  have col := S.d.local_b_add_sub_defect_le one_pos (hy.1.fin i) (hy'.1.fin i) (grid_bounded_one_iff_integer_step.2 (both i).1)
    (grid_bounded_one_iff_integer_step.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hOneLeJ) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem isFlat_range_of_graded {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} (hDataZ : HeightModel.BoxLawsWithUniformResidues R Z) :
    R.ForGenericSequence fun P => S.heightModel.DefectVanishesOn (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have hCountablePairs := GrowthScale.ForGenericSequence.forall_mem_countable count fun a _ => GrowthScale.ForGenericSequence.forall_mem_countable count fun b _ =>
    pairing_superadditive_eventually (S.K Z a) (S.K Z b)
  exact (hCountablePairs.and2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨h, hP⟩ =>
    S.heightModel.isFlat_range_of_superadditive hP hDataZ (S.heightModel.superadditive_of_dense hP hDataZ dense h)

end ScaledLimitSetup
end AuxiliaryTheory.GrowthScaleModels
