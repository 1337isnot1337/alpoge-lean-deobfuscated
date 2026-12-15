/- Reading edition
Defines asymptotic distance as the infimum of distances after adding growing multiples of
a fixed direction, proves it is a pseudometric, and derives gram identities when pairings
with that direction are additive.
-/

module

public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.Auxiliary.A.AdmissibleReparametrizationsOfFiltrations
import P.Filtrations.O.OppositePairBoxCompatibility
import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra
import P.PrimeCoordinates.M.MidpointsAndFlatOrthogonalSums
import P.PrimeCoordinates.J.JointMeasureMinimumMoments
import P.PrimeCoordinates.C.CellProjectionSplitSubmodules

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

private lemma gram_box_smul_self (V x : M.F) (s : ℝ≥0) : pairing2 V (x ⊞₂ s • V) = pairing2 V x + s * norm2 V ^ 2 := by
  have e := congrArg (fun z => norm2 z ^ 2) (Filtration2.box_smul_add x V s 1)
  simp only [normOf_box_sq, normOf_smul, inner_smul_right2, mul_pow] at e
  push_cast at e
  nlinarith [inner_comm V x, inner_comm V (x ⊞₂ s • V)]

private lemma gram_smul_add_smul_same (x x' : M.F) (a c : ℝ≥0) :
    pairing2 x' (a • x ⊞₂ c • x) = pairing2 x' (a • x) + pairing2 x' (c • x) := by
  rw [smul_box_smul_same, inner_smul_right2, inner_smul_right2, inner_smul_right2]; push_cast; ring

private lemma dist_gram_preserved_of_cancels {Ξ targetElement : M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N}
    {V : N.F} (inducedMap : FiniteRankModel.AsymptoticCompatibility d Ξ V) {y y' : M.F} (hy : Filtration2.CancelsOnSteps Ξ targetElement y)
    (hy' : Filtration2.CancelsOnSteps Ξ targetElement y') :
    dist (d.toFiltration3 y) (d.toFiltration3 y') = dist y y' ∧ pairing2 (d.toFiltration3 y) (d.toFiltration3 y') = pairing2 y y' := by
  have hr := inducedMap.preserves_pairing_of_additivity (hOpposite6.inner_box_of_compatible hy hy')
  refine ⟨hr, ?_⟩
  have h1 := dist_sq_eq_norm_sq_sub_inner (d.toFiltration3 y) (d.toFiltration3 y')
  have h2 := dist_sq_eq_norm_sq_sub_inner y y'
  rw [d.normOf_transfer, d.normOf_transfer, hr] at h1
  linarith

private lemma gram_add_smul_of_additive {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (t : ℝ≥0) :
    pairing2 u (u' ⊞₂ t • V) = pairing2 u u' + t * pairing2 u V := by
  have ht : pairing2 (t • V) (u ⊞₂ u') = pairing2 (t • V) u + pairing2 (t • V) u' := by simp [inner_smul_left2, h]; ring
  have hd := FieldInvariants.quadrilateral_sq_lower_bound
    (by rw [FieldInvariants.mid_box_of_gram_add ht]; exact dist_self_box _ _)
    (by rw [dist_comm]; exact dist_self_box u' (t • V)) (dist_self_box u (t • V))
  rw [dist_sq_eq_norm_sq_sub_inner u u', dist_sq_eq_norm_sq_sub_inner u (u' ⊞₂ t • V), dist_sq_eq_norm_sq_sub_inner u' (u ⊞₂ t • V),
    normOf_box_sq, normOf_box_sq] at hd
  linarith [inner_box_left_of_compatible u u' (t • V), inner_box_left_of_compatible u' u (t • V), inner_comm u' u, inner_smul_right2 t u V]

private lemma add_assoc_smul_of_additive {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : pairing2 u (u' ⊞₂ t • V) = pairing2 u u' + pairing2 u (t • V) := by
    rw [gram_add_smul_of_additive h t, inner_smul_right2]
  have hT : pairing2 (u ⊞₂ u') (t • V) = pairing2 u (t • V) + pairing2 u' (t • V) := by
    rw [inner_smul_right2, inner_smul_right2, inner_smul_right2, inner_comm _ V, h, inner_comm V u, inner_comm V u']
    ring
  have n1 := normOf_box_sq (u ⊞₂ u') (t • V)
  have hNormBoxAdd := normOf_box_sq u (u' ⊞₂ t • V)
  have hw : norm2 ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = norm2 (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [normOf_box_sq u u', normOf_box_sq u' (t • V)]
  refine eq_add_of_norm_le ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [inner_box_left_of_compatible u (u ⊞₂ u') (t • V), inner_box_left_of_compatible u u u', inner_box_left_of_compatible (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    inner_box_left_of_compatible (u' ⊞₂ t • V) u u', inner_box_left_of_compatible u' u' (t • V), inner_box_left_of_compatible (t • V) u' (t • V), inner_self u,
    inner_comm ((u ⊞₂ u') ⊞₂ t • V) u, inner_comm ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    inner_comm (u' ⊞₂ t • V) u, inner_comm (u' ⊞₂ t • V) u', inner_comm (u' ⊞₂ t • V) (t • V),
    inner_comm (t • V) u', inner_self u', inner_self (t • V), normOf_box_sq u u', normOf_box_sq u' (t • V)]

private lemma gram_assoc_smul_of_additive {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (t : ℝ≥0) :
    pairing2 V (u ⊞₂ (u' ⊞₂ t • V)) = pairing2 V u + pairing2 V (u' ⊞₂ t • V) := by
  rw [← add_assoc_smul_of_additive h t, gram_box_smul_self, gram_box_smul_self, h]; ring

private lemma add_smul_add_smul_of_additive {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : pairing2 V (u' ⊞₂ u) = pairing2 V u' + pairing2 V u := by rw [box_comm, h, add_comm]
  have h'' : pairing2 V ((u ⊞₂ s • V) ⊞₂ u') = pairing2 V (u ⊞₂ s • V) + pairing2 V u' := by
    rw [box_comm, add_comm]; exact gram_assoc_smul_of_additive h' s
  rw [← add_assoc_smul_of_additive h'' t, box_comm (u ⊞₂ s • V) u', ← add_assoc_smul_of_additive h' s,
    box_comm u' u, Filtration2.box_smul_add]

private lemma gram_add_smul_pair_of_additive {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (s t : ℝ≥0) :
    pairing2 (u ⊞₂ s • V) (u' ⊞₂ t • V) = pairing2 u u' + t * pairing2 u V + s * pairing2 u' V + s * t * norm2 V ^ 2 := by
  have hy : pairing2 V ((u' ⊞₂ t • V) ⊞₂ u) = pairing2 V (u' ⊞₂ t • V) + pairing2 V u := by
    rw [box_comm, add_comm, gram_assoc_smul_of_additive h]
  rw [inner_comm, gram_add_smul_of_additive hy s, inner_comm _ u, gram_add_smul_of_additive h t,
    inner_comm (u' ⊞₂ t • V) V, gram_box_smul_self V u' t, inner_comm V u']
  ring

private lemma box_linear_combinations (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [add_smul_add_smul_of_additive (gram_smul_add_smul_same x x' a c), smul_box_smul_same]

private lemma gram_two_combos_expand (x x' : M.F) (a b c d : ℝ≥0) : pairing2 (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * norm2 x ^ 2 + (a * d + b * c) * pairing2 x x' + b * d * norm2 x' ^ 2 := by
  rw [gram_add_smul_pair_of_additive (gram_smul_add_smul_same x x' a c), inner_smul_smul, inner_smul_left2, inner_smul_left2, inner_self]; ring

theorem preserves_pairing_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FiniteRankModel.dist_add_smul_eq_of_gram_add h t

theorem box_translates_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := add_smul_add_smul_of_additive h s t

theorem difference_measure_of_additivity (V u u' : M.F) (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    differenceMeasure (u ⊞₂ V) (u' ⊞₂ V) = differenceMeasure u u' := by
  obtain ⟨N, d, V', hg⟩ := FiniteRankModel.exists_asymptotic_compatibility M V
  have key {x y : M.F} (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) :
      Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 y) = Filtration2.jointMeasure x y := by
    refine Filtration2.joint_measure_map_of_inner_le _ _ _ (le_of_eq ?_)
    change pairing2 (d.toFiltration3 x) (d.toFiltration3 y) = pairing2 x y
    simp only [pairing2, FiniteRankModel.DimensionPreservingMap.normOf_transfer, hg.preserves_pairing_of_additivity e]
  have e2 : pairing2 V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      pairing2 V (u ⊞₂ (1 : ℝ≥0) • V) + pairing2 V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [add_smul_add_smul_of_additive h, gram_box_smul_self, gram_box_smul_self,
      gram_box_smul_self, h]; push_cast; ring
  unfold differenceMeasure
  rw [← one_smul ℝ≥0 V, ← key e2, hg.transfer_add_smul, hg.transfer_add_smul, one_smul,
    FieldInvariants.map_sub_jointMeasure_box_eq hg.of_equiv2 (hg.eval_pairing_cancels u) (hg.eval_pairing_cancels u'), key h]

theorem box_smul_assoc (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  Filtration2.box_smul_add x V s t

theorem orthogonal_subcones_box_identities {𝒦 subsetK : Set M.F} (hCone5 : IsBoxCone 𝒦) (hTangentK : IsBoxCone subsetK)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ subsetK, pairing2 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨FieldInvariants.dist_sq_box_eq_add hCone5 hTangentK h hx hx' hy hy', FieldInvariants.gram_box_eq_add hCone5 hTangentK h hx hx' hy hy',
    FieldInvariants.box_interchange hCone5 hTangentK h hx hx' hy hy'⟩

theorem flat_subcone_two_generators (x x' : M.F) : FlatSubcone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [box_zero]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, smul_box, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', box_linear_combinations]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [box_linear_combinations, gram_two_combos_expand, gram_two_combos_expand, gram_two_combos_expand]; push_cast; ring

theorem gram_combination_eq_zero {u x x' : M.F} (h : pairing2 u x = 0) (h' : pairing2 u x' = 0)
    (h'' : pairing2 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : pairing2 u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ pairing2 u (c • x ⊞₂ d • x') :=
    (by simp [inner_smul_right2, h, h'] : (0 : ℝ) = _).trans_le (inner_box_left_of_compatible u _ _)
  have e := box_linear_combinations x x' a b b a
  rw [add_comm b a, ← smul_box] at e
  have up := inner_box_left_of_compatible u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, inner_smul_right2] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem asymptotic_dist_eq_map_dist {N : FiniteRankModel.{0} K} {d : FiniteRankModel.DimensionPreservingMap M N} {Ξ : M.F} {targetElement : N.F}
    (h : FiniteRankModel.AsymptoticCompatibility d Ξ targetElement) (x y : M.F) : asymptoticDist Ξ x y = dist (d.toFiltration3 x) (d.toFiltration3 y) := by
  rw [h.dist_transfer_eq_iInf]; rfl

private theorem asymptotic_dist_le_shifted_dist (Ξ x y : M.F) (t : ℝ≥0) :
    asymptoticDist Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem tendsto_dist_translates (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (asymptoticDist Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_box_smul Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem asymptotic_dist_nonneg (Ξ x y : M.F) : 0 ≤ asymptoticDist Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem asymptotic_dist_le_dist (Ξ x y : M.F) : asymptoticDist Ξ x y ≤ dist x y := by
  simpa [MetricCone.zero_smul', MetricCone.box_zero] using asymptotic_dist_le_shifted_dist Ξ x y 0

theorem asymptotic_dist_comm (Ξ x y : M.F) : asymptoticDist Ξ x y = asymptoticDist Ξ y x := by simp only [asymptoticDist, dist_comm]

theorem asymptotic_dist_triangle (Ξ x y z : M.F) : asymptoticDist Ξ x z ≤ asymptoticDist Ξ x y + asymptoticDist Ξ y z := by
  obtain ⟨_, _, _, g⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  simpa only [asymptotic_dist_eq_map_dist g] using dist_triangle _ _ _

theorem asymptotic_dist_smul (Ξ x y : M.F) (c : ℝ≥0) : asymptoticDist Ξ (c • x) (c • y) = c * asymptoticDist Ξ x y := by
  obtain ⟨_, d, _, g⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  simp only [asymptotic_dist_eq_map_dist g, d.transfer_smul, MetricCone.dist_smul_smul2]

theorem controlled_approx_of_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : ControlledApprox Ξ x y :=
  le_antisymm (by simpa [h] using asymptotic_dist_le_shifted_dist Ξ x y t) (asymptotic_dist_nonneg Ξ x y)

theorem ControlledApprox.extendedGroupLaw {Ξ x y : M.F} (h : ControlledApprox Ξ x y) :
    x.extendedGroupLaw = y.extendedGroupLaw ∧ norm2 x = norm2 y ∧ pairing2 Ξ x = pairing2 Ξ y := by
  obtain ⟨N, d, targetElement, hg⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have hFiltrationEq : d.toFiltration3 x = d.toFiltration3 y := dist_eq_zero.mp ((asymptotic_dist_eq_map_dist hg x y).symm.trans h)
  refine ⟨by rw [← d.transfer_preserves_total x, ← d.transfer_preserves_total y, hFiltrationEq],
    by rw [← d.normOf_transfer x, ← d.normOf_transfer y, hFiltrationEq], ?_⟩
  rw [MetricCone.inner_comm, ← hg.inner_eq_integral_mul x, hFiltrationEq, hg.inner_eq_integral_mul y, MetricCone.inner_comm]

theorem controlled_approx_zero_iff {x y : M.F} : ControlledApprox 0 x y ↔ x = y := by
  simp only [ControlledApprox, asymptoticDist, MetricCone.smul_zero2, MetricCone.box_zero, ciInf_const, dist_eq_zero]

section IsFiberStable

variable {Ξ targetElement : M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement)

include hOpposite6

theorem asymptotic_dist_eq_of_cancellation {y y' : M.F} (hy : Filtration2.CancelsOnSteps Ξ targetElement y) (hy' : Filtration2.CancelsOnSteps Ξ targetElement y') :
    asymptoticDist Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, inducedMap⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  exact (asymptotic_dist_eq_map_dist inducedMap y y').trans (dist_gram_preserved_of_cancels hOpposite6 inducedMap hy hy').1

theorem gram_le_add_asymptotic_dist_mul_norm {x y u : M.F} (hy : Filtration2.CancelsOnSteps Ξ targetElement y) (hu : Filtration2.CancelsOnSteps Ξ targetElement u) :
    pairing2 x u ≤ pairing2 y u + asymptoticDist Ξ x y * norm2 u := by
  obtain ⟨N, d, V, inducedMap⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have h := inner_sub_le_norm_mul_dist (d.toFiltration3 u) (d.toFiltration3 x) (d.toFiltration3 y)
  rw [inner_comm (d.toFiltration3 u), inner_comm (d.toFiltration3 u), d.normOf_transfer, ← asymptotic_dist_eq_map_dist inducedMap,
    (dist_gram_preserved_of_cancels hOpposite6 inducedMap hy hu).2] at h
  nlinarith [d.inner_add_inner_nonpos x u]

theorem gram_le_and_approx_box_of_approx {x x' y y' : M.F} (hy : Filtration2.CancelsOnSteps Ξ targetElement y) (hy' : Filtration2.CancelsOnSteps Ξ targetElement y')
    (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ x' y') :
    pairing2 x x' ≤ pairing2 y y' ∧ (pairing2 y y' ≤ pairing2 x x' → ControlledApprox Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, inducedMap⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have ex := dist_eq_zero.1 ((asymptotic_dist_eq_map_dist inducedMap x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((asymptotic_dist_eq_map_dist inducedMap x' y').symm.trans h')
  have hk := (dist_gram_preserved_of_cancels hOpposite6 inducedMap hy hy').2
  have hp : pairing2 x x' ≤ pairing2 y y' := by simpa [ex, ex', hk] using d.inner_add_inner_nonpos x x'
  refine ⟨hp, fun hEquivalent => (asymptotic_dist_eq_map_dist inducedMap _ _).trans ?_⟩
  rw [d.transfer_add_of_inner_eq (by rw [ex, ex', hk]; exact le_antisymm hEquivalent hp), d.transfer_add_of_inner_eq hk, ex, ex', dist_self]

theorem norm_sq_add_asymptotic_dist_sq_le {x y : ℕ → M.F} (hy : ∀ i, Filtration2.CancelsOnSteps Ξ targetElement (y i))
    (h : ∀ i, ControlledApprox Ξ (x i) (y i)) (N : ℕ) :
    norm2 (prefixBarycenter x N) ^ 2 + asymptoticDist Ξ (prefixBarycenter x N) (prefixBarycenter y N) ^ 2 ≤ norm2 (prefixBarycenter y N) ^ 2 := by
  obtain ⟨N', d, V', inducedMap⟩ := FiniteRankModel.exists_asymptotic_compatibility M Ξ
  have e i : d.toFiltration3 (x i) = d.toFiltration3 (y i) := dist_eq_zero.1 ((asymptotic_dist_eq_map_dist inducedMap _ _).symm.trans (h i))
  have hm : d.toFiltration3 (prefixBarycenter y N) = prefixBarycenter (fun i => d.toFiltration3 (y i)) N :=
    map_barycenter_of_isometry_on hOpposite6.compatible_set_closed
      (fun u hu u' hu' => (asymptotic_dist_eq_map_dist inducedMap u u').symm.trans (asymptotic_dist_eq_of_cancellation hOpposite6 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := barycenter_variance_le (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.toFiltration3 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.toFiltration3 (prefixBarycenter x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.toFiltration3 (prefixBarycenter x N)) (d.toFiltration3 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (prefixBarycenter x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← asymptotic_dist_eq_map_dist inducedMap]
    exact pow_le_pow_left₀ (asymptotic_dist_nonneg _ _ _) (asymptotic_dist_le_dist _ _ _) 2
  have hBarycenterX := (uniform_barycenter_properties x N).2.1
  have hBarycenterMappedY := (uniform_barycenter_properties (fun i => d.toFiltration3 (y i)) N).2.1
  simp only [← e, d.normOf_transfer] at hBarycenterMappedY
  simp only [e] at hBarycenterMappedY
  rw [← prefixBarycenter, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hBarycenterMappedY, ← hm,
    ← asymptotic_dist_eq_map_dist inducedMap, d.normOf_transfer] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end IsFiberStable

theorem controlled_approx_box_direction {Ξ V V₁ V₂ x x' : M.F} (h : ControlledApprox Ξ x x') (o₁ : Filtration2.IsOpposite V V₁)
    (o₂ : Filtration2.IsOpposite V V₂) (k₁ : Filtration2.CancelsOnSteps V V₁ x) (k₁' : Filtration2.CancelsOnSteps V V₁ Ξ) (k₂ : Filtration2.CancelsOnSteps V V₂ x')
    (k₂' : Filtration2.CancelsOnSteps V V₂ Ξ) : ControlledApprox (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, Filtration2.IsOpposite V W → Filtration2.CancelsOnSteps V W z → Filtration2.CancelsOnSteps V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz hOpposite6 t => by
    rw [smul_box]
    exact ((o.smul t).box_add_assoc (o.compatible_smul_pair hz t) (o.compatible_smul_pair (o.compatible_smul hOpposite6 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : asymptoticDist Ξ x x' = 0)) (asymptotic_dist_nonneg _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using dist_box_eq_of_compatible (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem dim_matrix_steps_of_common_opposites {a b b' : M.F} (h : Filtration2.IsOpposite a b) (h' : Filtration2.IsOpposite a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b' (x i))
    (hy : ∀ k, Filtration2.CancelsOnSteps a b (y k) ∧ Filtration2.CancelsOnSteps a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FiniteRankModel.size2 (M := M) ((⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleModel.Sub.mapVector (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FiniteRankModel.size2 (M := M) ((⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleModel.Sub.mapVector (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  FieldInvariants.dim_matrix_steps_of_common_opposites h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end AuxiliaryTheory.PrimeCoordinates
