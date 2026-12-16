/- Reading edition
Defines asymptoticDist, ControlledApprox, and differenceMeasure, proves box-translation
laws, equates asymptoticDist to map distance under AsymptoticCompatibility, and proves
Gram, barycenter, and step-size laws under IsOpposite and CancelsOnSteps.
-/

module

public import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages
import P.Auxiliary.R.ReparametrizationByStepFunctions
import P.Filtrations.O.OppositeFiltrationSumCompatibility
import P.PrimeCoordinates.O.OppositeRepresentativesOfConeFunctionals
import P.PrimeCoordinates.O.OrthogonalConeBoxGeometry
import P.PrimeCoordinates.J.JointMeasureDifferenceInvariance
import P.PrimeCoordinates.S.SplitSubmodulesAndGradedTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def asymptoticDist (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def ControlledApprox (Ξ x y : M.F) : Prop := asymptoticDist Ξ x y = 0
def differenceMeasure (x y : M.F) : Measure ℝ := (Filtration2.jointMeasure x y).map fun q => q.1 - q.2

theorem dist_translates_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FiniteRankModel.dist_add_smul_eq_of_gram_add h t
private theorem gram_map_eq_of_dist_eq {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {u u' : M.F}
    (e : dist (d.toFiltration3 u) (d.toFiltration3 u') = dist u u') : pairing2 (d.toFiltration3 u) (d.toFiltration3 u') = pairing2 u u' := by
  rw [pairing2, pairing2, e, d.normOf_transfer, d.normOf_transfer]
private theorem gram_map_box_smul_right {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {V : M.F} {V' : N.F} (hAsymptoticCompat : FiniteRankModel.AsymptoticCompatibility d V V')
    (u u' : M.F) (t : ℝ≥0) : pairing2 (d.toFiltration3 u) (d.toFiltration3 (u' ⊞₂ t • V)) = pairing2 (d.toFiltration3 u) (d.toFiltration3 u') + t * pairing2 u V := by
  rw [hAsymptoticCompat.transfer_add_smul, hAsymptoticCompat.isOpposite.inner_box_smul_of_cancels (hAsymptoticCompat.eval_pairing_cancels u') (hAsymptoticCompat.eval_pairing_cancels u), hAsymptoticCompat.pairing_preserved]
private theorem gram_box_smul (u V : M.F) (s : ℝ≥0) : pairing2 (u ⊞₂ s • V) V = pairing2 u V + s * norm2 V ^ 2 := by
  obtain ⟨N, d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M V
  rw [← hAsymptoticCompat.pairing_preserved, inner_comm, gram_map_box_smul_right hAsymptoticCompat, inner_comm, hAsymptoticCompat.pairing_preserved, inner_self]
private theorem gram_translates_of_additivity {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (s t : ℝ≥0) :
    pairing2 (u ⊞₂ s • V) (u' ⊞₂ t • V) = pairing2 u u' + t * pairing2 u V + s * pairing2 u' V + s * t * norm2 V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M V
    refine (d.pairing_le_transfer _ _).trans_eq ?_
    rw [gram_map_box_smul_right hAsymptoticCompat, inner_comm, gram_map_box_smul_right hAsymptoticCompat, inner_comm, gram_map_eq_of_dist_eq (hAsymptoticCompat.preserves_dist_of_additivity h), gram_box_smul]
    ring
  · refine le_of_eq_of_le ?_ (FiltrationGeometry2.gram_sum_le_gram_box_box u (s • V) u' (t • V))
    rw [inner_smul_right2, inner_smul_left2, inner_smul_smul, inner_self, inner_comm V u']
    ring
theorem box_translates_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : norm2 ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = norm2 ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [normOf_box_sq, gram_translates_of_additivity h, inner_smul_right2, normOf_smul, inner_comm _ V, h, NNReal.coe_add]
    ring
  refine (eq_add_of_norm_le ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 sq).ge ?_).symm
  have h₁ := FiltrationGeometry2.gram_sum_le_gram_box_box (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := FiltrationGeometry2.gram_sum_le_gram_box_box (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := inner_add_le_inner_box u u u'
  have h₄ := inner_add_le_inner_box u' u u'
  rw [inner_self, inner_comm _ (_ ⊞₂ _)] at h₃ h₄
  rw [inner_comm u' u] at h₄
  rw [sq]
  simp only [normOf_box_sq, inner_smul_right2, inner_smul_left2, inner_self, normOf_smul, inner_comm _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem difference_measure_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    differenceMeasure (u ⊞₂ V) (u' ⊞₂ V) = differenceMeasure u u' := by
  obtain ⟨N, d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M V
  have law : ∀ x y : M.F, dist (d.toFiltration3 x) (d.toFiltration3 y) = dist x y → Filtration2.jointMeasure x y = Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 y) :=
    fun x y e => (Filtration2.joint_measure_map_of_inner_le _ _ _ (gram_map_eq_of_dist_eq e).le).symm
  have box : ∀ x, d.toFiltration3 (x ⊞₂ V) = d.toFiltration3 x ⊞₂ d.toFiltration3 V := fun x => d.transfer_add_of_inner_eq (hAsymptoticCompat.pairing_preserved x)
  have e : dist (d.toFiltration3 (u ⊞₂ V)) (d.toFiltration3 (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, hAsymptoticCompat.isOpposite.dist_box_right_eq_of_cancellation (hAsymptoticCompat.eval_pairing_cancels u) (hAsymptoticCompat.eval_pairing_cancels u'), hAsymptoticCompat.preserves_dist_of_additivity h, ← dist_translates_of_additivity V u u' h 1, one_smul]
  rw [differenceMeasure, differenceMeasure, law _ _ e, law _ _ (hAsymptoticCompat.preserves_dist_of_additivity h), box, box]
  exact FiltrationGeometry2.map_sub_jointMeasure_box_eq hAsymptoticCompat.isOpposite (hAsymptoticCompat.eval_pairing_cancels u) (hAsymptoticCompat.eval_pairing_cancels u')
theorem box_smul_assoc (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  Filtration2.box_smul_add x V s t
theorem orthogonal_subcones_box_identities {𝒦 secondCone : Set M.F} (hCone1 : IsBoxCone 𝒦) (hCone2 : IsBoxCone secondCone) (h : ∀ x ∈ 𝒦, ∀ y ∈ secondCone, pairing2 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ secondCone) (hy' : y' ∈ secondCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨FiltrationGeometry2.dist_sq_box_eq_add hCone1 hCone2 h hx hx' hy hy', FiltrationGeometry2.gram_box_eq_add hCone1 hCone2 h hx hx' hy hy', FiltrationGeometry2.box_interchange hCone1 hCone2 h hx hx' hy hy'⟩
private theorem gram_additive_on_ray (x x' : M.F) (a c : ℝ≥0) :
    pairing2 x' (a • x ⊞₂ c • x) = pairing2 x' (a • x) + pairing2 x' (c • x) := by
  simp only [smul_box_smul_same, inner_smul_right2, NNReal.coe_add, add_mul]
private theorem box_two_generator_combinations (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [box_translates_of_additivity x' _ _ (gram_additive_on_ray x x' a c), smul_box_smul_same]
theorem flat_subcone_two_generators (x x' : M.F) : FlatSubcone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [smul_box, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, box_two_generator_combinations x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [box_two_generator_combinations, gram_translates_of_additivity (gram_additive_on_ray x x' _ _), inner_smul_left2, inner_smul_right2, NNReal.coe_add]
    ring
theorem gram_combination_eq_zero {u x x' : M.F} (h : pairing2 u x = 0) (h' : pairing2 u x' = 0) (h'' : pairing2 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    pairing2 u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ pairing2 u (c • x ⊞₂ d • x') := fun c d => by
    simpa [inner_smul_right2, h, h'] using inner_add_le_inner_box u (c • x) (d • x')
  have sum := inner_add_le_inner_box u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [box_two_generator_combinations, add_comm b a, ← smul_box, inner_smul_right2] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem asymptotic_dist_eq_map_dist {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {Ξ : M.F} {targetFiltration : N.F} (h : FiniteRankModel.AsymptoticCompatibility d Ξ targetFiltration) (x y : M.F) :
    asymptoticDist Ξ x y = dist (d.toFiltration3 x) (d.toFiltration3 y) := (h.dist_transfer_eq_iInf x y).symm
private theorem asymptotic_dist_le_translated_dist (Ξ x y : M.F) (t : ℝ≥0) : asymptoticDist Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendsto_dist_translates (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (asymptoticDist Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_box_smul Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem asymptotic_dist_nonneg (Ξ x y : M.F) : 0 ≤ asymptoticDist Ξ x y := le_ciInf fun _ => dist_nonneg
theorem asymptotic_dist_le_dist (Ξ x y : M.F) : asymptoticDist Ξ x y ≤ dist x y := by simpa using asymptotic_dist_le_translated_dist Ξ x y 0
theorem asymptotic_dist_comm (Ξ x y : M.F) : asymptoticDist Ξ x y = asymptoticDist Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem asymptotic_dist_triangle (Ξ x y z : M.F) : asymptoticDist Ξ x z ≤ asymptoticDist Ξ x y + asymptoticDist Ξ y z := by
  obtain ⟨N, d, targetFiltration, hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  simp only [asymptotic_dist_eq_map_dist hAsymptoticCompat, dist_triangle]
theorem asymptotic_dist_smul (Ξ x y : M.F) (c : ℝ≥0) : asymptoticDist Ξ (c • x) (c • y) = c * asymptoticDist Ξ x y := by
  obtain ⟨N, d, targetFiltration, hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  simp only [asymptotic_dist_eq_map_dist hAsymptoticCompat, d.transfer_smul, MetricCone.dist_smul_smul]
theorem controlled_approx_of_translate_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : ControlledApprox Ξ x y :=
  le_antisymm ((asymptotic_dist_le_translated_dist Ξ x y t).trans_eq (dist_eq_zero.2 h)) (asymptotic_dist_nonneg Ξ x y)
private theorem controlled_approx_iff_map_eq {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {Ξ : M.F} {targetFiltration : N.F} (hAsymptoticCompat : FiniteRankModel.AsymptoticCompatibility d Ξ targetFiltration)
    {x y : M.F} : ControlledApprox Ξ x y ↔ d.toFiltration3 x = d.toFiltration3 y := by rw [ControlledApprox, asymptotic_dist_eq_map_dist hAsymptoticCompat, dist_eq_zero]
theorem ControlledApprox.measure_norm_pairing_eq {Ξ x y : M.F} (h : ControlledApprox Ξ x y) : x.marginalMeasure = y.marginalMeasure ∧ norm2 x = norm2 y ∧ pairing2 Ξ x = pairing2 Ξ y := by
  obtain ⟨N, d, targetFiltration, hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have e := (controlled_approx_iff_map_eq hAsymptoticCompat).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.transfer_preserves_distribution, e, d.transfer_preserves_distribution]
  · rw [← d.normOf_transfer, e, d.normOf_transfer]
  · rw [inner_comm, ← hAsymptoticCompat.pairing_preserved, e, hAsymptoticCompat.pairing_preserved, inner_comm]
theorem controlled_approx_zero_iff {x y : M.F} : ControlledApprox 0 x y ↔ x = y := by simp [ControlledApprox, asymptoticDist]
section OppositeCancellation
variable {Ξ oppositeDir : M.F} (hFiltrationRelation : Filtration2.IsOpposite Ξ oppositeDir)
include hFiltrationRelation
theorem asymptotic_dist_eq_of_cancellation {y y' : M.F} (hy : Filtration2.CancelsOnSteps Ξ oppositeDir y) (hy' : Filtration2.CancelsOnSteps Ξ oppositeDir y') : asymptoticDist Ξ y y' = dist y y' := by
  simp only [asymptoticDist, (hFiltrationRelation.smul _).dist_box_right_eq_of_cancellation (hFiltrationRelation.compatible_smul_pair hy _) (hFiltrationRelation.compatible_smul_pair hy' _), ciInf_const]
private theorem gram_map_eq_of_cancellation {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {V' : N.F} (hAsymptoticCompat : FiniteRankModel.AsymptoticCompatibility d Ξ V') {y y' : M.F}
    (hy : Filtration2.CancelsOnSteps Ξ oppositeDir y) (hy' : Filtration2.CancelsOnSteps Ξ oppositeDir y') : pairing2 (d.toFiltration3 y) (d.toFiltration3 y') = pairing2 y y' :=
  gram_map_eq_of_dist_eq ((asymptotic_dist_eq_map_dist hAsymptoticCompat y y').symm.trans (asymptotic_dist_eq_of_cancellation hFiltrationRelation hy hy'))
theorem gram_le_add_asymptotic_dist_mul_norm {x y u : M.F} (hy : Filtration2.CancelsOnSteps Ξ oppositeDir y) (hu : Filtration2.CancelsOnSteps Ξ oppositeDir u) :
    pairing2 x u ≤ pairing2 y u + asymptoticDist Ξ x y * norm2 u := by
  obtain ⟨N, d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have distBound2 := inner_sub_le_norm_mul_dist (d.toFiltration3 u) (d.toFiltration3 x) (d.toFiltration3 y)
  rw [gram_map_eq_of_cancellation hFiltrationRelation hAsymptoticCompat hu hy, d.normOf_transfer, ← asymptotic_dist_eq_map_dist hAsymptoticCompat, inner_comm u y] at distBound2
  linarith [d.pairing_le_transfer u x, inner_comm u x]
theorem gram_le_and_approx_box_of_approx {x x' y y' : M.F} (hy : Filtration2.CancelsOnSteps Ξ oppositeDir y) (hy' : Filtration2.CancelsOnSteps Ξ oppositeDir y') (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ x' y') :
    pairing2 x x' ≤ pairing2 y y' ∧ (pairing2 y y' ≤ pairing2 x x' → ControlledApprox Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  rw [controlled_approx_iff_map_eq hAsymptoticCompat] at h h' ⊢
  have hGramEq := gram_map_eq_of_cancellation hFiltrationRelation hAsymptoticCompat hy hy'
  have e : pairing2 (d.toFiltration3 x) (d.toFiltration3 x') = pairing2 y y' := by rw [h, h', hGramEq]
  refine ⟨(d.pairing_le_transfer x x').trans_eq e, fun le => ?_⟩
  rw [d.transfer_add_of_inner_eq (le_antisymm (e.trans_le le) (d.pairing_le_transfer x x')), d.transfer_add_of_inner_eq hGramEq, h, h']
theorem norm_sq_add_asymptotic_dist_sq_le {x y : ℕ → M.F} (hy : ∀ i, Filtration2.CancelsOnSteps Ξ oppositeDir (y i)) (h : ∀ i, ControlledApprox Ξ (x i) (y i)) (N : ℕ) :
    norm2 (prefixBarycenter x N) ^ 2 + asymptoticDist Ξ (prefixBarycenter x N) (prefixBarycenter y N) ^ 2 ≤ norm2 (prefixBarycenter y N) ^ 2 := by
  obtain ⟨N', d, V', hAsymptoticCompat⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have e : ∀ i, d.toFiltration3 (x i) = d.toFiltration3 (y i) := fun i => (controlled_approx_iff_map_eq hAsymptoticCompat).1 (h i)
  have map : d.toFiltration3 (prefixBarycenter y N) = prefixBarycenter (fun i => d.toFiltration3 (y i)) N :=
    map_barycenter_of_isometry_on hFiltrationRelation.compatible_set_closed (fun u hu u' hu' => (asymptotic_dist_eq_map_dist hAsymptoticCompat u u').symm.trans (asymptotic_dist_eq_of_cancellation hFiltrationRelation hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := barycenter_variance_le (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.toFiltration3 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.toFiltration3 (prefixBarycenter x N))
  have distBound2 : ∑ i ∈ Finset.range (N + 1), dist (d.toFiltration3 (prefixBarycenter x N)) (d.toFiltration3 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (prefixBarycenter x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← asymptotic_dist_eq_map_dist hAsymptoticCompat]
    exact pow_le_pow_left₀ (asymptotic_dist_nonneg _ _ _) (asymptotic_dist_le_dist _ _ _) 2
  have hx := (uniform_barycenter_properties x N).2.1
  have hy' := (uniform_barycenter_properties (fun i => d.toFiltration3 (y i)) N).2.1
  simp only [← e, d.normOf_transfer] at hy'
  simp only [e] at hy'
  rw [← prefixBarycenter, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← asymptotic_dist_eq_map_dist hAsymptoticCompat,
    d.normOf_transfer] at var
  linarith [div_le_div_of_nonneg_right distBound2 pos.le]
end OppositeCancellation
theorem controlled_approx_box_direction {Ξ V V₁ V₂ x x' : M.F} (h : ControlledApprox Ξ x x') (o₁ : Filtration2.IsOpposite V V₁) (o₂ : Filtration2.IsOpposite V V₂)
    (k₁ : Filtration2.CancelsOnSteps V V₁ x) (k₁' : Filtration2.CancelsOnSteps V V₁ Ξ) (k₂ : Filtration2.CancelsOnSteps V V₂ x') (k₂' : Filtration2.CancelsOnSteps V V₂ Ξ) :
    ControlledApprox (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (asymptotic_dist_le_translated_dist _ x x' t).trans ?_) h) (asymptotic_dist_nonneg _ _ _)
  rw [smul_box, ← (o₁.smul t).box_assoc_of_compatible (o₁.compatible_smul_pair k₁ t) (o₁.compatible_smul_pair (o₁.compatible_smul k₁' t) t),
    ← (o₂.smul t).box_assoc_of_compatible (o₂.compatible_smul_pair k₂ t) (o₂.compatible_smul_pair (o₂.compatible_smul k₂' t) t)]
  simpa using dist_box_le_add_dist (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem dim_matrix_steps_of_common_opposites {a b b' : M.F} (h : Filtration2.IsOpposite a b) (h' : Filtration2.IsOpposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b' (x i))
    (hy : ∀ k, Filtration2.CancelsOnSteps a b (y k) ∧ Filtration2.CancelsOnSteps a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FiniteRankModel.relativeDimension (M := M) ((⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleModel.Sub.mapVector (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FiniteRankModel.relativeDimension (M := M) ((⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleModel.Sub.mapVector (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  FiltrationGeometry2.dim_matrix_steps_of_common_opposites h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end AuxiliaryTheory.PrimeCoordinates
