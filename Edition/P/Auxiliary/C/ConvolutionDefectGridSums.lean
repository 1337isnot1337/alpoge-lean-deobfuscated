/- Reading edition
Computes the mapped convolution defect of grid-bounded filtrations as finite grid sums,
proves translation and scaling invariance, summability against prime-weighted logarithms,
and a supermodularity-type inequality over generated subspaces.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.L.LatticeConvolutionOddEvenSplitting
import P.Auxiliary.G.GridBoundedFiltrationsAndDiscreteConvolution
import P.Auxiliary.L.LogSummableLocalLiftPairs
import P.Analytic.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem grid_bounded_one_iff_integer_step {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {R : ℕ} :
    GridBounded y 1 R ↔ LocalModels.IsIntegerStep y R := by
  simp only [GridBounded, LocalModels.IsIntegerStep, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem GridBounded.box {L : Type} [CompleteValuedLattice L] {y z : Filtration2 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R)
    (hz : GridBounded z δ R') : GridBounded (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [GridBounded.box_step_eq_discrete_conv hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, Filtration2.box_step_eq_iSup_int]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [Filtration2.box_step_eq_iSup_int, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem GridBounded.box_step_eq_iSup_int {L : Type} [CompleteValuedLattice L] {y z : Filtration2 L} {δ R : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R)
    (hz : GridBounded z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [GridBounded.box_step_eq_discrete_conv hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem GridBounded.integral_eq_sum {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {δ R : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.step_decomposition a))).trans
    (integral_ceil_div_eq_sum hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace ArithmeticModel
variable {A : ArithmeticModel} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem map_vector_nonneg (y z : A.M.F) : 0 ≤ A.mapVector ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def convolutionDefect (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.placeImage ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.placeImage ℓ (y.step a ⊓
      z.step (c - a)))

private theorem map_vector_eq_integral (y z : A.M.F) : A.mapVector ℓ y z = ∫ c, (convolutionDefect ℓ y z c).toReal := rfl

private theorem convolution_defect_reindex {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : convolutionDefect ℓ y' z' c = convolutionDefect ℓ y z (θ c) := by
  simp only [convolutionDefect, hy, hz, h, Filtration2.box_step_reparametrize θ hφ hy hz h]
  exact iInf_finset_sup_of_surjective (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.placeImage ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem map_vector_eq_lifted_sum (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    A.mapVector ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2 ℓ).toReal := by
  have hY := hy.sample_bounds_and_top hδ le_rfl
  have hDataZ := hz.sample_bounds_and_top hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integral_ceil_div_eq_sum hδ (fun i => ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).indicator2 ℓ).toReal) _ fun i hi => ?_)
  · rw [GridBounded.box_step_eq_discrete_conv hδ hy hz, LocalLiftPair.indicator2, liftedConvolution_fst]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.rel_anti_right _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, liftedConvolution_snd]; simp only [Function.comp_def, hz.step_sub_grid_eq_ceil_sub hδ c]
    · refine ((A.placeImage ℓ).mono (GridBounded.inf_step_le_rounded_inf hδ hy c a)).trans ?_
      rw [hz.step_sub_grid_eq_ceil_sub hδ c, lift_inf2]
      exact (LatticeConvolution.inf_le_conv (canonicalLift_preserves_bounds hY.1) (canonicalLift_preserves_bounds hDataZ.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [LocalLiftPair.indicator2, liftedConvolution_fst, (A.pl ℓ).T.rel_eq_zero_of_le, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (hDataZ.2.symm.trans_le (hDataZ.1.anti (by omega)))
    rw [liftedConvolution_snd]
    refine ((A.placeImage ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [LatticeConvolution.conv_eq_bot_of_two_mul_lt hDataZ.1 (by omega), lift_bot]
    exact bot_le

private theorem lifted_indicator_eq_rel (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (i : ℤ) :
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2 ℓ = (A.pl
        ℓ).T.rel (A.placeImage ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.placeImage ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [LocalLiftPair.indicator2, liftedConvolution_fst, liftedConvolution_snd, GridBounded.box_step_eq_iSup_int hδ hy hz] <;> rfl

theorem map_vector_translate (y z : A.M.F) (c c' : ℝ) : A.mapVector ℓ (y.translate2 c) (z.translate2 c') = A.mapVector ℓ y
    z := by
  simp_rw [map_vector_eq_integral, convolution_defect_reindex ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (Filtration2.step_translate y c)
    (Filtration2.step_translate z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (convolutionDefect ℓ y z x).toReal) (c + c')

theorem map_vector_smul (ξ : ℝ≥0) (y z : A.M.F) : A.mapVector ℓ (ξ • y) (ξ • z) = ξ * A.mapVector ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Filtration2.smul_eq_actOn, Filtration2.scale_zero, ← Filtration2.zero_eq_mk2, map_vector_eq_lifted_sum ℓ one_pos GridBounded.topPath
      GridBounded.topPath]
  have hXiRealPos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [map_vector_eq_integral, convolution_defect_reindex ℓ (OrderIso.divRight₀ (ξ : ℝ) hXiRealPos) (OrderIso.divRight₀ (ξ : ℝ)
      hXiRealPos).surjective
    (Filtration2.smul_step_of_ne_zero hξ y) (Filtration2.smul_step_of_ne_zero hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (convolutionDefect ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos hXiRealPos, smul_eq_mul]

theorem map_vector_eq_grid_sum (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    A.mapVector ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.placeImage ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.placeImage ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [map_vector_eq_lifted_sum ℓ hδ hy hz, lifted_indicator_eq_rel ℓ hδ hy hz]
end ArithmeticModel

namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ}
include d
open ArithmeticModel

private theorem is_growth_function_of_sampled_steps (δ R : ℝ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (i : ℤ) :
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).Good :=
  liftedConvolution_isGrowthFunction d (fun j => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩) i

private theorem hasSum_weighted_map_vector (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz :
    GridBounded z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.mapVector ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((is_growth_function_of_sampled_steps d δ R compatibility_of_successive_data hFixedPair i).fin.summable_weight_mul_toReal hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [map_vector_eq_lifted_sum ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem grid_convolution_rel_ne_top (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R)
    (hz : GridBounded z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.placeImage ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.placeImage ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← lifted_indicator_eq_rel ℓ hδ hy hz]
  exact (is_growth_function_of_sampled_steps d _ _ compatibility_of_successive_data hFixedPair i).fin.apply_ne_top ℓ

theorem summable_log_mul_map_vector (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R)
    (hz : GridBounded z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.mapVector ℓ y z := by
  exact (hasSum_weighted_map_vector d hδ compatibility_of_successive_data hFixedPair hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem grid_box_weighted_degree_le (hδ : 0 < δ) (hR : δ ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz :
    GridBounded z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.mapVector ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := exists_dyadic_cover_log_bound ((one_le_div hδ).2 hR)
  have hY := hy.sample_bounds_and_top hδ le_rfl
  have hDataZ := hz.sample_bounds_and_top hδ le_rfl
  have key := weighted_convolution_lower_bound d hY.1 hDataZ.1 hq (hY.2.trans hDataZ.2.symm) (fun j => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [LatticeConvolution.conv] at key
  simp only [GridBounded.box_step_eq_iSup_int hδ hy hz, (hasSum_weighted_map_vector d hδ compatibility_of_successive_data hFixedPair hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end DegreeTheory
end AuxiliaryTheory
