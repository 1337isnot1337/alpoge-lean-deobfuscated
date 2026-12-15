/- Reading edition
Converts big-O bounds into eventual inequalities, shows λᵢ² ≤ Jᵢ eventually, computes
normalized local pairing limits at a single prime, and derives generic superadditivity and
defect vanishing statements.
-/

module
public import P.Auxiliary.L.LevelWitnessModelInstancePart2
public import P.Auxiliary.G.GenericSequencePrimeFilterClosure
public import P.Auxiliary.S.ShearInvarianceTransfer
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.S.SquarefreeSinglePrimeReduction

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace Sieve2
variable {R : GrowthScale} (S : FinitePlace2 R) {f : ℕ → ℝ}

theorem eventually_le_pow_succ_of_isBigO {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.hIndexJ.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi hIndexJ
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans hIndexJ)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hIndexJ) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem eventually_le_of_isBigO_rpow (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have hRpowTendsto := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.hIndexJ.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, FiltrationApproximation.eventually_one_le_J R, hRpowTendsto] with i hi hIndexJ hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem eventually_lam_sq_le_J_rpow : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.eventualGrowthBound, FiltrationApproximation.eventually_one_le_J R] with i hi hIndexJ
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem height_isBigO_J_sq {y} (h : S.IsAdmissibleExtension y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_lam_sq_le_J_rpow S, FiltrationApproximation.eventually_one_le_J R] with i hi hIndexJ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem tendsto_const_div_lam_sq (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (FiltrationApproximation.tendsto_lambda_atTop S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_pairing2 (hP : (Place2.fin P).withinBounds R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.DegreeCompatible y x.1) {n}
    (hn : S.IsBoundedVolumeZeroFamily P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.stageFactor (.fin P)).busemannSlope x (S.point2 P n))) := by
  refine ((S.finite_stage_factor_spec hP).hTendsto15 x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have hLogPrimeNeZero : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, FinitePlace2.primeSupport_prime, Finset.sum_singleton]
  exact mul_div_mul_left _ _ hLogPrimeNeZero

theorem tendsto_pairing_proj_div_lam_sq (hP : (Place2.fin P).withinBounds R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.DegreeCompatible y x.1)
    (hy' : S.DegreeCompatible y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).nu2 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.stageFactor (.fin P)).busemannSlope x ((S.stageFactor (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.finite_stage_factor_spec hP).hBounded18 z y' hy'
  rw [hν]
  refine (tendsto_pairing2 hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem exists_common_eventual_integer_step {y y' : ℕ → S.A.M.F} (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, hRhoStep, hρ⟩ := h.range
  obtain ⟨ρ', hRhoPrimeStep, hRhoBound⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [eventually_le_of_isBigO_rpow ((hρ.add hRhoBound).add (FiltrationApproximation.const_isBigO_J_tenth R 1)),
    eventually_le_pow_succ_of_isBigO (height_isBigO_J_sq h), eventually_le_pow_succ_of_isBigO (height_isBigO_J_sq h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (hRhoStep i).mono (by omega), (hRhoPrimeStep i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem pairing_superadditive_eventually (x z : S.X) : R.ForGenericSequence fun P => S.exists_geometric_base_change.pairingSuperadditive (.fin P) x z := by
  have hy := S.rep_spec2 x
  have hy' := S.rep_spec2 z
  have hBox := (FinitePlace2.DegreeCompatible.box hy hy').1
  obtain ⟨ρ, hρ⟩ := exists_common_eventual_integer_step hy.1 hy'.1
  refine ((GrowthScale.exists_prime_sequence_of_eventually (FinitePlace2.eventually_reduction_box_error_le hρ)).conj2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.finite_stage_factor_spec hP).surj p
  have hPrimeEventually := hℓ.mono fun i hi => hi.1
  have lim := ((tendsto_pairing2 hP hPrimeEventually hy hn).add (tendsto_pairing2 hP hPrimeEventually hy' hn)).sub (tendsto_const_div_lam_sq S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (tendsto_pairing2 (x := x ⊞ z) hP hPrimeEventually hBox hn) ?_
  filter_upwards [hℓ, hρ, FiltrationApproximation.eventually_one_le_J R] with i hi hr hIndexJ
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨hFirstLe, hSecondLe, ly, hYPrimeGrid, -⟩ := hr
  have key := S.d.local_b_add_sub_defect_le one_pos hFirstLe hSecondLe (grid_bounded_one_iff_integer_step.2 ly) (grid_bounded_one_iff_integer_step.2 hYPrimeGrid) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ hIndexJ) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem isFlat_range_of_graded {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} (hDataZ : HeightModel.StructuralData R Z) :
    R.ForGenericSequence fun P => S.exists_geometric_base_change.DefectVanishesOn (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, hTCountable, hTDense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have hAllPairs : R.ForGenericSequence fun P => ∀ q ∈ T ×ˢ T, S.exists_geometric_base_change.pairingSuperadditive (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    GrowthScale.ForGenericSequence.forall_mem_countable (hTCountable.prod hTCountable) fun q _ => pairing_superadditive_eventually (S.K Z q.1) (S.K Z q.2)
  refine (hAllPairs.conj2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨h, hP⟩ => ?_
  exact HeightModel.isFlat_range_of_superadditive S.exists_geometric_base_change hP hDataZ
    (HeightModel.superadditive_of_dense S.exists_geometric_base_change hP hDataZ hTDense fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end Sieve2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
