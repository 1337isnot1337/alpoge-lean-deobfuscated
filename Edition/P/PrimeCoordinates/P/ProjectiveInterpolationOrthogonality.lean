/- Reading edition
Proves distance, Gram, orthogonality, and shift laws for fibreInterp with opposite
pairs. For TransportedFamily B and admissible weights, dist (B.F a d) (B.F a' d)^2
= ∫(a - a')^2 ∂B.m (d ≠ 0), and box dist^2 splits for linearly independent d, d'.
-/

module

public import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

section ProjectiveLine2
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem inv_projective_embedding_apply (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v
theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) : fibreInterp p C z s = fibreInterp p C z' s :=
  supportFiberLimit_congr p _ _ _ _ fun v hWitness => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    rw [inv_projective_embedding_apply, h w hw]
theorem dist_projective_op_le_sum : dist (fibreInterp p C z s) (fibreInterp p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (dist_supportFiberLimit_le p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_projective_embedding_apply]
theorem sum_gram_le_gram_fibre_interp (u : M.F) : ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  refine (sum_gram_le_supportFiberLimit p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, inv_projective_embedding_apply]
private theorem cancels_on_embedded_points {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.PairingSumZero n n' (z v)) :
    ∀ v ∈ C.map (embed2 p), Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := fun v hWitness => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
  rw [inv_projective_embedding_apply]
  exact (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk w hw)
theorem orthogonal_projective_op {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.PairingSumZero n n' (z v)) :
    MetricCone.PairingSumZero n n' (fibreInterp p C z s) :=
  (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).1 (support_fiber_cancels_on_steps p _ _ _ hn (cancels_on_embedded_points C hn hk))
theorem projective_op_box_smul {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.PairingSumZero n n' (z v)) (c : ℝ≥0) :
    fibreInterp p C (fun v => z v ⊞₂ c • n) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (support_fiber_add_smul p _ _ _ hn (cancels_on_embedded_points C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end ProjectiveLine2

structure CompatibleOppositePairs (n₀ n₀' n₁ n₁' : M.F) : Prop where
  first_join_eq_zero : n₀ ⊞₂ n₀' = 0
  second_opposite : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.PairingSumZero n₀ n₀' n₁
def OrthogonalToBoth (n₀ n₀' n₁ n₁' x : M.F) : Prop := MetricCone.PairingSumZero n₀ n₀' x ∧ MetricCone.PairingSumZero n₁ n₁' x

namespace CompatibleOppositePairs
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : CompatibleOppositePairs n₀ n₀' n₁ n₁')
include T
theorem orthogonal_to_both_box (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) : OrthogonalToBoth n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.first_join_eq_zero hx.1 hy.1, .box T.second_opposite hx.2 hy.2⟩
theorem orthogonal_to_both_projective_op {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, OrthogonalToBoth n₀ n₀' n₁ n₁' (z v)) (s) : OrthogonalToBoth n₀ n₀' n₁ n₁' (fibreInterp p C z s) :=
  ⟨orthogonal_projective_op C s T.first_join_eq_zero fun v hWitness => (hz v hWitness).1, orthogonal_projective_op C s T.second_opposite fun v hWitness => (hz v hWitness).2⟩
private theorem orthogonal_box_smul_second (hx : MetricCone.PairingSumZero n₀ n₀' x) (c : ℝ≥0) : MetricCone.PairingSumZero n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.first_join_eq_zero hx (T.keep.smul c)
theorem shift (hx : MetricCone.PairingSumZero n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_box, box_comm (c • n₀), PairingSumZero.box_assoc2 (smul_box_eq_zero T.first_join_eq_zero c) (hx.smul_left2 c) ((T.keep.smul c).smul_left2 c)]
theorem box_assoc2 (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.orthogonal_to_both_box hx hy).1, T.shift hy.1, PairingSumZero.box_assoc2 (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c) (hy.2.smul_left2 c),
    PairingSumZero.box_assoc2 (smul_box_eq_zero T.first_join_eq_zero c) (hx.1.smul_left2 c) ((T.orthogonal_box_smul_second hy.1 c).smul_left2 c)]
theorem dist_box_eq_of_orthogonalToBoth (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    PairingSumZero.dist_box_right_eq_of_orthogonal (smul_box_eq_zero T.first_join_eq_zero c) ((T.orthogonal_box_smul_second hx.1 c).smul_left2 c) ((T.orthogonal_box_smul_second hy.1 c).smul_left2 c),
    PairingSumZero.dist_box_right_eq_of_orthogonal (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c) (hy.2.smul_left2 c)]
theorem box_translation_interchange (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.orthogonal_to_both_box hx hy).1, PairingSumZero.box_assoc2 (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c) (hy.2.smul_left2 c),
    box_comm x (y ⊞₂ c • n₁),
    PairingSumZero.box_assoc2 (smul_box_eq_zero T.first_join_eq_zero c) ((T.orthogonal_box_smul_second hy.1 c).smul_left2 c) (hx.1.smul_left2 c), box_comm (c • n₀) x,
    box_comm (c • n₁) y, box_comm]
theorem pairing_box_right (hx : MetricCone.PairingSumZero n₀ n₀' x) : pairing2 x (n₀ ⊞₂ n₁) = pairing2 x n₀ + pairing2 x n₁ := by
  rw [box_comm, PairingSumZero.inner_box_right_of_pairingSumZero T.first_join_eq_zero T.keep hx, add_comm]
theorem projective_op_pair_shift {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, OrthogonalToBoth n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    fibreInterp p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [projective_op_congr C s fun v hWitness => T.shift (hz v hWitness).1 c, projective_op_box_smul C s T.first_join_eq_zero fun v hWitness => T.orthogonal_box_smul_second (hz v hWitness).1 c,
    projective_op_box_smul C s T.second_opposite fun v hWitness => (hz v hWitness).2, T.shift (T.orthogonal_to_both_projective_op hz s).1]
end CompatibleOppositePairs

theorem gram_projective_op_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, pairing2 (z v) n = 0 ∧ pairing2 (z v) n' = 0) (s) : pairing2 (fibreInterp p C z s) n = 0 := by
  have a := sum_gram_le_gram_fibre_interp (z := z) C s n
  have b := sum_gram_le_gram_fibre_interp (z := z) C s n'
  rw [Finset.sum_eq_zero fun v hWitness => (h v hWitness).1] at a
  rw [Finset.sum_eq_zero fun v hWitness => (h v hWitness).2] at b
  linarith [inner_add_nonpos_of_box_eq_zero hn (fibreInterp p C z s)]

theorem zero_weight_admissible : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
theorem integrable_mul_comp {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨hMulMeasurable, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp hMulMeasurable).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section TransportedFamily
variable (B : TransportedFamily p M) {d d' : CoordSpace p} {a b a' b' : ℝ → ℝ≥0}
theorem F_zero_weight (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_smul_weight zero_weight_admissible 0 hd
theorem dist_F_sq_eq_integral_sq_sub (ha : isAdmissibleWeight p a) (ha' : isAdmissibleWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : isAdmissibleWeight p a) (hb : isAdmissibleWeight p b) => integrable_mul_comp B.measure_compl_support_eq_zero ha hb
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_F_F_same ha ha hd, B.gram_F_F_same ha' ha' hd, B.gram_F_F_same ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem admissible_F_range_closed_under_operations (hd : d ≠ 0) : IsBoxCone {x | ∃ a, isAdmissibleWeight p a ∧ B.F a d = x} where
  zero := ⟨0, zero_weight_admissible, F_zero_weight B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.F_smul_weight ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.F_add_weight ha hb hd⟩
theorem dist_sq_box_independent_weights (hd : LinearIndependent (ZMod p) ![d, d']) (ha : isAdmissibleWeight p a) (hb : isAdmissibleWeight p b)
    (ha' : isAdmissibleWeight p a') (hb' : isAdmissibleWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (orthogonal_subcones_box_identities (admissible_F_range_closed_under_operations B (hd.ne_zero 0)) (admissible_F_range_closed_under_operations B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.gram_F_F_indep ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end TransportedFamily

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
