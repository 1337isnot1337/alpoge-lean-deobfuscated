/- Reading edition
Proves continuity of the cone norm and passes to the limit along uniformly approximating
sequences of admissible weights to establish the exact integral squared norm formula for
general admissible fibre perturbations.
-/

module
public import P.ZeroEstimates.F.FibreNormFormulaApproximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem continuous_normFromZero : Continuous fun x : M.F => norm2 x := by
  unfold norm2
  exact continuous_id.dist continuous_const

theorem fibreInterp_normSq_of_approx (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v))
    (scaled_mul_add_le_mul gatheredCopy : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, isAdmissibleWeight p (scaled_mul_add_le_mul k v)) (hAdmissibleBit : ∀ k v, isAdmissibleWeight p (gatheredCopy k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(scaled_mul_add_le_mul k v μ : ℝ) - d v μ| ≤ e k ∧ |(gatheredCopy k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (scaled_mul_add_le_mul k v) v ⊞₂ V B (gatheredCopy k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, normSqIntegrand N (scaled_mul_add_le_mul k) (gatheredCopy k) μ ∂B.m + norm2 (fibreInterp p N y s) ^ 2) :
    norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, normSqIntegrand N d c μ ∂B.m + norm2 (fibreInterp p N y s) ^ 2 := by
  have hOneMemIco : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 hOneMemIco).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (fibreInterp p N (fun v => (ratio_scalar_descends B (scaled_mul_add_le_mul k v) v ⊞₂ V B (gatheredCopy k v)) ⊞₂ y v) s)
      (fibreInterp p N (fun v => (ratio_scalar_descends B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (dist_fibre_interp_le_sum_dist N s).trans ?_
    calc ∑ v ∈ N, dist ((ratio_scalar_descends B (scaled_mul_add_le_mul k v) v ⊞₂ V B (gatheredCopy k v)) ⊞₂ y v) ((ratio_scalar_descends B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
          have h1 := dist_embed_le_sqrt_sum B (hdk k v) (hd v) (projective_vector_ne_zero v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := dist_V_le B (hAdmissibleBit k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (scaled_mul_add_le_mul k v) (projectiveVector v)) (B.F (d v) (projectiveVector v)) + dist (V B (gatheredCopy k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (scaled_mul_add_le_mul k v) v ⊞₂ V B (gatheredCopy k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((continuous_normFromZero.tendsto _).comp ht).pow 2
  choose dBound2 hDLeMax using fun v => (hd v).2
  choose auxWeight hWeightLower using fun v => (hc v).2
  set D := ∑ v ∈ N, (dBound2 v : ℝ)
  set C := ∑ v ∈ N, (auxWeight v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, normSqIntegrand N (scaled_mul_add_le_mul k) (gatheredCopy k) μ ∂B.m) atTop
      (𝓝 (∫ μ, normSqIntegrand N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (measurable_norm_sq_integrand N (fun v => (hdk k v).1) fun v => (hAdmissibleBit k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_mem_interval B.measure_compl_support_eq_zero] with μ hμ
      rw [Real.norm_of_nonneg (norm_sq_integrand_nonneg _ _ _ _)]
      refine norm_sq_integrand_le_of_bounds hμ (fun v hWitness => ?_) (fun v hWitness => ?_)
      · have h1 := le_abs_self ((scaled_mul_add_le_mul k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ dBound2 v := by exact_mod_cast hDLeMax v ⟨μ, hμ, rfl⟩
        have h3 : (dBound2 v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (dBound2 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hWitness
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((gatheredCopy k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ auxWeight v := by exact_mod_cast hWeightLower v ⟨μ, hμ, rfl⟩
        have h3 : (auxWeight v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (auxWeight v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hWitness
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [ae_mem_interval B.measure_compl_support_eq_zero] with μ hμ
      have hx : Tendsto (fun k => fun v => scaled_mul_add_le_mul k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => gatheredCopy k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (limitDensity N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (continuous_limit_density2 N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (limitDensity N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold normSqIntegrand
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (norm2 (fibreInterp p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem fibreInterp_normSq_eq (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, normSqIntegrand N d c μ ∂B.m + norm2 (fibreInterp p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose scaled_mul_add_le_mul gatheredCopy hdk hAdmissibleBit happ hk using fun k : ℕ => exists_eventually_reindex_sequence B N s hy d c hd hc (hδ k)
  have hInvSuccPMulP : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine fibreInterp_normSq_of_approx B N s d c hd hc scaled_mul_add_le_mul gatheredCopy hdk hAdmissibleBit (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← hInvSuccPMulP k]
    exact happ k v μ hμ

end ZeroEstimates.Cone.PerturbedInterpolationNorm
