/- Reading edition
Expresses prime corrections for grid filtrations as finite sums, proves logarithmically
weighted summability and transfers an approximate lattice inequality to filtration
convolution.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.D.DyadicLatticeConvolutionEstimates
import P.Auxiliary.G.GridFiltrationConvolution
import P.Auxiliary.W.WeightedFrobeniusConvolutionBound
import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem grid_bounded_one_iff_integer_step {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {R : ℕ} :
    GridBounded y 1 R ↔ LocalModels.IsIntegerStep y R := by
  simp only [GridBounded, LocalModels.IsIntegerStep, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem GridBounded.box {L : Type} [CompleteValuedLattice L] {y z : Filtration2 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R') :
    GridBounded (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.box_step_eq_discrete_conv hδ hz, hy.box_step_eq_discrete_conv hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [Filtration2.box_step_eq_iSup_int]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Filtration2.box_step_eq_iSup_int]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem GridBounded.box_step_eq_iSup_int {L : Type} [CompleteValuedLattice L] {y z : Filtration2 L} {δ R : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.box_step_eq_discrete_conv hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, LatticeConvolution.conv]
theorem GridBounded.integral_eq_sum {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {δ R : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.sample_bounds_and_top hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_ceil_div_eq_sum hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.step_eq_ceil_mul]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace ArithmeticModel
variable {A : ArithmeticModel} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem map_vector_nonneg (y z : A.M.F) : 0 ≤ A.mapVector ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def convolutionDefect (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.transferMap ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.transferMap ℓ (y.step a ⊓ z.step (c - a)))

private theorem map_vector_eq_integral (y z : A.M.F) : A.mapVector ℓ y z = ∫ c, (convolutionDefect ℓ y z c).toReal := rfl

private theorem convolution_defect_reindex {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : convolutionDefect ℓ y' z' c = convolutionDefect ℓ y z (θ c) := by
  simp only [convolutionDefect, Filtration2.box_step_reparametrize θ hφ hy hz h, hy, hz, h]
  exact iInf_finset_sup_of_surjective _ (fun a => A.transferMap ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem convolution_defect_eq_lifted (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (c : ℝ) : convolutionDefect ℓ y z c =
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).indicator2 ℓ := by
  classical
  rw [convolutionDefect, LocalLiftPair.indicator2, liftedConvolution_fst, ← hy.box_step_eq_discrete_conv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_anti_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [liftedConvolution_snd, Finset.sup_image, Function.comp_def, hz.step_sub_grid_eq_ceil_sub hδ, le_refl]
  · refine ((A.transferMap ℓ).mono (hy.inf_step_le_rounded_inf hδ c a)).trans ?_
    rw [hz.step_sub_grid_eq_ceil_sub hδ, lift_inf2]
    exact (LatticeConvolution.inf_le_conv (canonicalLift_preserves_bounds (hy.sample_bounds_and_top hδ le_rfl).1) (canonicalLift_preserves_bounds (hz.sample_bounds_and_top hδ le_rfl).1).anti _ _).2 ℓ

private theorem map_vector_eq_lifted_sum (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    A.mapVector ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2 ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.sample_bounds_and_top hδ le_rfl
  obtain ⟨hDataZ, hz'⟩ := hz.sample_bounds_and_top hδ le_rfl
  simp only [map_vector_eq_integral, convolution_defect_eq_lifted ℓ hδ hy hz]
  refine integral_ceil_div_eq_sum hδ (fun i => ((liftedConvolution _ _ _ i).indicator2 ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((LatticeConvolution.inf_le_conv (canonicalLift_preserves_bounds hY) (canonicalLift_preserves_bounds hDataZ).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.transferMap ℓ).mono (le_top.trans hy'.ge))
      ((A.transferMap ℓ).mono (le_top.trans (hz'.ge.trans (hDataZ.anti (by omega)))))
  · rw [liftedConvolution_fst, LatticeConvolution.conv_eq_bot_of_two_mul_lt hDataZ (not_le.1 h), lift_bot]
    exact bot_le

private theorem lifted_indicator_eq_rel (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (i : ℤ) :
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2 ℓ =
      (A.pl ℓ).T.rel (A.transferMap ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.transferMap ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [LocalLiftPair.indicator2, liftedConvolution_fst, liftedConvolution_snd, hy.box_step_eq_iSup_int hδ hz, LatticeConvolution.conv]

theorem map_vector_translate (y z : A.M.F) (c c' : ℝ) : A.mapVector ℓ (y.translate2 c) (z.translate2 c') = A.mapVector ℓ y z := by
  have h := convolution_defect_reindex ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.step_translate c) (z.step_translate c') fun a b => by simp; ring
  simp only [map_vector_eq_integral, h]
  exact integral_sub_right_eq_self (fun a => (convolutionDefect ℓ y z a).toReal) (c + c')

theorem map_vector_smul (ξ : ℝ≥0) (y z : A.M.F) : A.mapVector ℓ (ξ • y) (ξ • z) = ξ * A.mapVector ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', map_vector_eq_lifted_sum ℓ one_pos GridBounded.topPath GridBounded.topPath]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := convolution_defect_reindex ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (Filtration2.smul_step_of_ne_zero hξ y) (Filtration2.smul_step_of_ne_zero hξ z) fun a b => sub_div a b _
  simp only [map_vector_eq_integral, h]
  exact (Measure.integral_comp_div (fun a => (convolutionDefect ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem map_vector_eq_grid_sum (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    A.mapVector ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.transferMap ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.transferMap ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [map_vector_eq_lifted_sum ℓ hδ hy hz, lifted_indicator_eq_rel ℓ hδ hy hz]
end ArithmeticModel

namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ}
include d
open ArithmeticModel

private theorem lifted_convolution_is_growth (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (i : ℤ) :
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).Good :=
  liftedConvolution_isGrowthFunction d (fun _ => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩) i

private theorem hasSum_weighted_map_vector (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.mapVector ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indicator2 ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.lifted_convolution_is_growth compatibility_of_successive_data hFixedPair i).fin.summable_weight_mul_toReal hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [map_vector_eq_lifted_sum ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem grid_convolution_rel_ne_top (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.transferMap ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.transferMap ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  lifted_indicator_eq_rel ℓ hδ hy hz i ▸ (d.lifted_convolution_is_growth compatibility_of_successive_data hFixedPair i).fin.apply_ne_top ℓ
theorem summable_log_mul_map_vector (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.mapVector ℓ y z :=
  (d.hasSum_weighted_map_vector hδ compatibility_of_successive_data hFixedPair hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem grid_box_weighted_degree_le (hδ : 0 < δ) (hR : δ ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.mapVector ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.sample_bounds_and_top hδ le_rfl
  obtain ⟨hDataZ, hz'⟩ := hz.sample_bounds_and_top hδ le_rfl
  obtain ⟨q, hq, hCount⟩ := exists_dyadic_cover_log_bound ((one_le_div hδ).2 hR)
  have hConv := weighted_convolution_lower_bound d hY hDataZ hq (hy'.trans hz'.symm) (fun _ => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩) χ h₀ hw hχ
  have hProductBound3 : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left hConv hδ.le
  simp only [(d.hasSum_weighted_map_vector hδ compatibility_of_successive_data hFixedPair hy hz hw).tsum_eq, hy.box_step_eq_iSup_int hδ hz]
  simp only [LatticeConvolution.conv, mul_sub, mul_add] at this
  linarith

end DegreeTheory
end AuxiliaryTheory
