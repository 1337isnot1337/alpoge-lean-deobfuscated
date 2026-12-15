/- Reading edition
Establishes closure properties of cone orthogonality to opposite pairs, proves Gram
pairing vanishing for fibre interpolations against line, hyperplane, V, and axis
generators, and shows orthogonal perturbations extract linearly from fibre interpolation.
-/

module
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
public import P.CoordinateModels.S.SupportFiberLimitInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

theorem gram_eq_zero_of_orthogonal_nonneg {n n' z : M.F} (h : MetricCone.Orthogonal2 n n' z) (h₁ : 0 ≤ pairing2 z n) (h₂ : 0 ≤ pairing2 z n') :
    pairing2 z n = 0 := by
  unfold MetricCone.Orthogonal2 at h; linarith

theorem orthogonal_boxAdd_of_opposite {n n' x y : M.F} (hn : Filtration2.IsOpposite n n') (hx : MetricCone.Orthogonal2 n n' x) (hy : MetricCone.Orthogonal2 n n' y) :
    MetricCone.Orthogonal2 n n' (x ⊞₂ y) := by
  unfold MetricCone.Orthogonal2 at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := inner_box_left_of_compatible (x ⊞₂ y) n n'
  rw [h0, inner_zero_right2] at h1
  have h2 := inner_box_left_of_compatible n x y
  have h3 := inner_box_left_of_compatible n' x y
  rw [inner_comm n x, inner_comm n y, inner_comm n (x ⊞₂ y)] at h2
  rw [inner_comm n' x, inner_comm n' y, inner_comm n' (x ⊞₂ y)] at h3
  linarith

theorem orthogonal_smul_left {n n' x : M.F} (hx : MetricCone.Orthogonal2 n n' x) (a : ℝ≥0) : MetricCone.Orthogonal2 n n' (a • x) := by
  unfold MetricCone.Orthogonal2 at *
  rw [inner_smul_left2, inner_smul_left2, ← mul_add, hx, mul_zero]


section ProjectiveLineEstimates
variable (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {y : M.F}
include hγ

theorem exists_ne_projective_point (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem line_hyp_opposite_of_ne {s t : OnePoint (ZMod p)} (h : t ≠ s) : Filtration2.IsOpposite (ratio_scalar_descends B γ s) (hyp B γ t) :=
  B.of_equiv2 hγ (admissible_projectiveForm t) (projectiveForm_vector_ne_zero h)

theorem SlotIndex.gram_line_and_hyp_eq_zero (hy : SlotIndex B γ y) (s : OnePoint (ZMod p)) : pairing2 y (ratio_scalar_descends B γ s) = 0 ∧ pairing2 y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_projective_point hγ s
  have h1 := SlotIndex.orthogonal_point_hyp hγ hy ht
  have h2 := SlotIndex.orthogonal_point_hyp hγ hy (Ne.symm ht)
  exact ⟨gram_eq_zero_of_orthogonal_nonneg h1 (hy s).1 (hy t).2,
    by have := gram_eq_zero_of_orthogonal_nonneg h2 (hy t).1 (hy s).2; unfold MetricCone.Orthogonal2 at h2; linarith⟩

theorem SlotIndex.vectorJet_gram_V_and_orthogonal (hy : SlotIndex B γ y) : pairing2 y (V B γ) = 0 ∧ pairing2 y (V' B γ) = 0 := by
  have hZeroNeInfty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := plane_pair_eq_projective_sums B hγ hZeroNeInfty
  have h1 := inner_box_left_of_compatible y (ratio_scalar_descends B γ ((0 : ZMod p) : OnePoint (ZMod p))) (ratio_scalar_descends B γ OnePoint.infty)
  have h2 := inner_box_left_of_compatible y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := SlotIndex.orthogonal_plane_pair hγ hy
  unfold MetricCone.Orthogonal2 at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, SlotIndex B γ (z v))
include hz

theorem fibreInterp_gram_eq_zero (s u : OnePoint (ZMod p)) : pairing2 (fibreInterp p N z s) (ratio_scalar_descends B γ u) = 0 ∧ pairing2 (fibreInterp p N z s) (hyp B γ u) = 0 ∧
    pairing2 (fibreInterp p N z s) (V B γ) = 0 ∧ pairing2 (fibreInterp p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_projective_point hγ u
  have hlh : ratio_scalar_descends B γ u ⊞₂ hyp B γ t = 0 := line_hyp_opposite_of_ne B hγ ht
  have hPointAddHypZero : ratio_scalar_descends B γ t ⊞₂ hyp B γ u = 0 := line_hyp_opposite_of_ne B hγ (Ne.symm ht)
  have hVAddVPrimeZero : V B γ ⊞₂ V' B γ = 0 := opposite_V B hγ
  refine ⟨ProjectiveGram.gram_projective_op_eq_zero hlh (fun v hWitness => ⟨(SlotIndex.gram_line_and_hyp_eq_zero B hγ (hz v hWitness) u).1, (SlotIndex.gram_line_and_hyp_eq_zero B hγ (hz v hWitness) t).2⟩) s,
    ProjectiveGram.gram_projective_op_eq_zero ((box_comm _ _).trans hPointAddHypZero) (fun v hWitness => ⟨(SlotIndex.gram_line_and_hyp_eq_zero B hγ (hz v hWitness) u).2,
      (SlotIndex.gram_line_and_hyp_eq_zero B hγ (hz v hWitness) t).1⟩) s,
    ProjectiveGram.gram_projective_op_eq_zero hVAddVPrimeZero (fun v hWitness => SlotIndex.vectorJet_gram_V_and_orthogonal B hγ (hz v hWitness)) s,
    ProjectiveGram.gram_projective_op_eq_zero ((box_comm _ _).trans hVAddVPrimeZero) (fun v hWitness => (SlotIndex.vectorJet_gram_V_and_orthogonal B hγ (hz v hWitness)).symm) s⟩

end ProjectiveLineEstimates


theorem fibreInterp_boxAdd_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, MetricCone.Orthogonal2 n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => z v ⊞₂ c v • n) s = fibreInterp p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold fibreInterp
  have h := CoordinateModels.WindowEstimates.support_fiber_limit_add (p := p) (N := N.map (embed2 p)) (z := fun u => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) hn
    (by intro u hu; obtain ⟨v, hWitness, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v hWitness)
    (fun u => c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) (embed2 p s)
  rw [h, Finset.sum_map]
  simp

section LayerDecomposition
variable (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
include hγ

theorem gram_coordinate_eq_zero {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : pairing2 z (ratio_scalar_descends B γ u) = 0)
    (hh : pairing2 z (hyp B γ u) = 0) (hl' : pairing2 z (ratio_scalar_descends B γ t) = 0) (hh' : pairing2 z (hyp B γ t) = 0) : pairing2 z (coordinateSetoid B γ u) = 0 := by
  have e1 : 0 ≤ pairing2 z (coordinateSetoid B γ u) := by
    unfold coordinateSetoid; rw [inner_smul_right2]
    have := inner_box_left_of_compatible z (ratio_scalar_descends B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ pairing2 z (coordinateSetoid B γ t) := by
    unfold coordinateSetoid; rw [inner_smul_right2]
    have := inner_box_left_of_compatible z (ratio_scalar_descends B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : coordinateSetoid B γ u ⊞₂ coordinateSetoid B γ t = 0 := opposite_projective_midpoints2 B hγ (Ne.symm ht)
  have hCoordSetoidPair := inner_box_left_of_compatible z (coordinateSetoid B γ u) (coordinateSetoid B γ t)
  rw [h0, inner_zero_right2] at hCoordSetoidPair
  linarith

theorem gram_coordinate_vertical_eq_zero (u : OnePoint (ZMod p)) : pairing2 (coordinateSetoid B γ u) (V B γ) = 0 ∧ pairing2 (coordinateSetoid B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_projective_point hγ u
  obtain ⟨hV, hV'⟩ := plane_pair_eq_projective_sums B hγ (Ne.symm ht)
  have huCoord := (orthogonal_plane_pair B hγ hγ u).1
  unfold MetricCone.Orthogonal2 at huCoord
  have hPointPointUU := gram_point_point B hγ hγ u u
  have hPointHypTU := gram_point_hyp B hγ hγ t u
  have hPointHypUU := gram_point_hyp B hγ hγ u u
  have hPointHypUT := gram_point_hyp B hγ hγ u t
  have hHypHypUU := gram_hyp_hyp B hγ hγ u u
  have hHypHypUT := gram_hyp_hyp B hγ hγ u t
  have hPointPointUT := gram_point_point B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at hPointPointUU hPointHypTU hPointHypUU hPointHypUT hHypHypUU hHypHypUT hPointPointUT
  have a1 : 0 ≤ pairing2 (coordinateSetoid B γ u) (V B γ) := by
    rw [inner_comm]; unfold coordinateSetoid; rw [inner_smul_right2]
    have b1 := inner_box_left_of_compatible (V B γ) (ratio_scalar_descends B γ u) (hyp B γ u)
    have b2 := inner_box_left_of_compatible (hyp B γ u) (ratio_scalar_descends B γ u) (ratio_scalar_descends B γ t)
    rw [← hV] at b2
    have first_index_card_le_two_pow_T := inner_box_left_of_compatible (ratio_scalar_descends B γ u) (ratio_scalar_descends B γ u) (ratio_scalar_descends B γ t)
    rw [← hV] at first_index_card_le_two_pow_T
    rw [inner_comm (V B γ) (ratio_scalar_descends B γ u), inner_comm (V B γ) (hyp B γ u)] at b1
    rw [inner_comm (hyp B γ u) (ratio_scalar_descends B γ u), inner_comm (hyp B γ u) (ratio_scalar_descends B γ t)] at b2
    have : 0 ≤ pairing2 (V B γ) (ratio_scalar_descends B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ pairing2 (coordinateSetoid B γ u) (V' B γ) := by
    rw [inner_comm]; unfold coordinateSetoid; rw [inner_smul_right2]
    have b1 := inner_box_left_of_compatible (V' B γ) (ratio_scalar_descends B γ u) (hyp B γ u)
    have b2 := inner_box_left_of_compatible (ratio_scalar_descends B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at b2
    have first_index_card_le_two_pow_T := inner_box_left_of_compatible (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at first_index_card_le_two_pow_T
    rw [inner_comm (V' B γ) (ratio_scalar_descends B γ u), inner_comm (V' B γ) (hyp B γ u)] at b1
    have : 0 ≤ pairing2 (V' B γ) (ratio_scalar_descends B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end LayerDecomposition

end ZeroEstimates.Cone.PerturbedInterpolationNorm
