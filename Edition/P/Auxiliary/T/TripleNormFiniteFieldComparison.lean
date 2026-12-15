/- Reading edition
Combines controlled filtration approximations and independent auxiliary coordinates to
bound a triple norm expression for two integer processes with separated logarithmic
widths.
-/

module

public import P.Auxiliary.T.TripleNormUltralimitContinuity
public import P.Auxiliary.P.PrimePowerShiftGramInequality
public import P.Auxiliary.H.HeightModelWeightAndGramEstimates
import P.Auxiliary.V.VanishingEntropyErrorsAtFinitePlaces

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem controlled_triple_filtration_reduction {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IsAdmissibleExtension (y v)) :
    S.ControlledApprox (fun p => S.A.restrictValue p.2 (S.degree_blockSum_ge (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _) (fun v => S.A.restrictValue p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine controlledApprox_of_dist_le_one ((triple_growth_and_reduction_bounds one_le_two fun v => growth_bounds_of_admissible (h v)).2.mono fun p hp => ?_)
  rwa [← triple_eq_of_fin_three] at hp
theorem exists_independent_pair_approximation {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.PrimePowerApproximation Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.indexedPrimeFilter, Indep (fun ω α => E p α ω) (PrimeCoordinates.pair2 (natCoordinate (q p.1) (l₁ p.1)) (natCoordinate (q p.1) (l₂ p.1)))) ∧
      S.ControlledApprox (fun p => perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _)
          (fun v => zetaSumTriple (S.ζ p) (E p) v ⊞₂ flipFirstBlock (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _) (zetaSumTriple (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness hDataZ.1 hDataZ.prime_power_equidistribution
  obtain ⟨I, hI⟩ := hE.exists_injective_variable_code
  have adm : ∀ v, S.IsAdmissibleExtension (S.rep (S.processSumTriple Z v)) := fun v => (S.rep_spec2 _).1
  choose I' hI' using fun v i => ((adm v).fin i).exists_on
  choose q odd hq using fun i => exists_odd_nat_near (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => exists_injective_variable_code (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have hFinMod : S.AsympMonotone q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, GrowthScale.eventually_log_q_le_log_J_mul (hq.mono fun i h => h.2.2), S.eventually_lambda_bounds] with i h lq ⟨hIndexJ, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    hFinMod.residue_zero_iff_exists_nsmul adm hd (fun i v => hI' v i _ ?_) (S.controlledApprox_form_reduction hDataZ hz hE)⟩
  · exact PrimeCoordinates.indep_of_disjoint_supports hp pair_dependsOn_support ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendsto_interpolation_norm {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.PrimePowerApproximation Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => MetricCone.norm2 (perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _)
        (zetaSumTriple (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.indexedPrimeFilter
      (𝓝 (S.tripleNormLimit (S.exists_geometric_base_change.ζ 1 (Z 0)) (S.exists_geometric_base_change.ζ 1 (Z 0 + Z 1)) (S.exists_geometric_base_change.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_spec2 (S.processSumTriple Z v)
  have lim := (S.tendsto_tripleNormLimit (rep 0) (rep 1) (rep 2)).comp R.tendsto_fst_primesFilter
  have profile_le_add_abs : S.ControlledApprox (fun p => residueTripleFiltration S.A p.2 fun v => S.A.restrictValue p.2 (S.rep (S.processSumTriple Z v) p.1))
      fun p => residueTripleFiltration S.A p.2 (zetaSumTriple (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (dist_and_norm_charPGlued_le (S.A.res p.2).mass p.2 standardThreePoints_injective _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.controlledApprox_form_reduction hDataZ hz hE v)
  refine ((S.controlled_triple_filtration_reduction fun v => (rep v).1).trans profile_le_add_abs).tendsto_scaled_norm ?_
  simp only [ArithmeticModel.norm_reduce]
  exact lim

theorem posHyp (hn : 0 < R.n) : ∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, 0 < R.budget (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.tripleNormLimit (S.exists_geometric_base_change.ζ 1 (Z 0)) (S.exists_geometric_base_change.ζ 1 (Z 0 + Z 1)) (S.exists_geometric_base_change.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hDataZ _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, hzSpec⟩ := S.exists_independent_pair_approximation hDataZ hz
  have e := IsLittleO.tendsto_div_nhds_zero hzSpec
  have N := S.tendsto_interpolation_norm hDataZ hz hE
  have k := S.tendstoKappa.comp R.tendsto_fst_primesFilter
  have k₁ := S.tendstoRatio.comp R.tendsto_fst_primesFilter
  have g := R.tendsto_sqrt_inv_twentieth_root.comp R.tendsto_fst_primesFilter
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have conditionalEntropy_le_error_bound := S.eventually_entropy_error_bounds (by positivity) (GrowthScale.eventually_log_q_le_log_J_mul (hq.mono fun i h => h.2.2))
  filter_upwards [S.scheme_tensor_admissible, hE.1, hi, tendsto_comap.eventually R.eventually_mem_primeWindow, R.tendsto_fst_primesFilter.eventually
    (hq.and (conditionalEntropy_le_error_bound.and ((GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 2).and (S.tendsto_lambda_ultrafilter.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, hLambdaBounds, relativeMass⟩
  have hJ8 : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.mem_coefficient_window_iff hw (by linarith)).2.2.2
  have hMulBound6 : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have hSecondProduct : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hJ8]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (weighted_pair_of_combination_laws hζ hu)
  refine normalize_prime_power_inequality relativeMass f₁ f₂ (prime_power_shift_inequality hζ hu hSecondProduct hl hi hε (one_div_le_one_div_of_le two_pos hLambdaBounds) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((dist_box_eq_of_compatible _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
