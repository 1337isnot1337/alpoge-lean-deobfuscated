/- Reading edition
Defines point and hyperplane families over ℙ¹(𝔽ₚ) transported from a base model, proves
opposite pairs, Gram orthogonality and positivity facts, and an interpolation formula for
scaled indicator families.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

public import P.Auxiliary.O.OrthogonalCoreCompatibleFamily

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ImportedGap

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

section InfiniteField

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem invFun_projective_embedding (v : OnePoint (ZMod p)) :
    Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective v

theorem projective_op_congr (h : ∀ v ∈ N, z v = z' v) : fibreInterp p N z s = fibreInterp p N z' s := by
  unfold fibreInterp
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  simpa only [invFun_projective_embedding] using h u hu

theorem dist_fibre_interp_le_sum_dist : dist (fibreInterp p N z s) (fibreInterp p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold fibreInterp; refine (dist_supportFiberLimit_le p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, invFun_projective_embedding]

theorem forty_sigma_le_two_hundred_sq : fibreInterp p N (fun _ => (0 : M.F)) s = 0 := by unfold fibreInterp; exact supportFiberLimit_zero p _ _

theorem norm_fibreInterp_independent (s') : norm2 (fibreInterp p N z s) = norm2 (fibreInterp p N z s') := by unfold fibreInterp; exact norm_supportFiberLimit_indep p _ _ _ _

variable {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Orthogonal2 n n' (z v))

include hn hk

theorem orthogonal_fibre_interp : Orthogonal2 n n' (fibreInterp p N z s) := by
  refine (hn.compatible_iff_inner_add_eq_zero _).1 (support_fiber_cancels_on_steps p _ _ _ hn fun v hWitness => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  rw [invFun_projective_embedding]; exact (hn.compatible_iff_inner_add_eq_zero _).2 (hk u hu)

theorem fibre_interp_box_const_smul (c : ℝ≥0) :
    fibreInterp p N (fun v => z v ⊞₂ c • n) s = fibreInterp p N z s ⊞₂ (N.card * c) • n := by
  unfold fibreInterp
  rw [support_fiber_add_smul p _ _ _ hn (fun v hWitness => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  rw [invFun_projective_embedding]; exact (hn.compatible_iff_inner_add_eq_zero _).2 (hk u hu)

end InfiniteField

section lineFamilyEstimates

variable {s t : OnePoint (ZMod p)}

theorem projectiveForm_vector_eq_zero (s : OnePoint (ZMod p)) : projectiveForm2 s (projectiveVector s) = 0 := by
  cases s <;> simp [projectiveForm2, projectiveVector, coordForm_e]

theorem projectiveForm_vector_ne_zero (h : s ≠ t) : projectiveForm2 s (projectiveVector t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [projectiveForm2, projectiveVector, coordForm_e, sub_eq_zero, eq_comm]

theorem projectiveVectors_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveVector s, projectiveVector t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [projectiveForm_vector_eq_zero, projectiveForm_vector_ne_zero h.symm] using congrArg (projectiveForm2 t) hab
  · simpa [projectiveForm_vector_eq_zero, projectiveForm_vector_ne_zero h] using congrArg (projectiveForm2 s) hab

theorem projectiveForms_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveForm2 s, projectiveForm2 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [projectiveForm_vector_eq_zero, projectiveForm_vector_ne_zero h] using LinearMap.congr_fun hab (projectiveVector t)
  · simpa [projectiveForm_vector_eq_zero, projectiveForm_vector_ne_zero h.symm] using LinearMap.congr_fun hab (projectiveVector s)

end lineFamilyEstimates

private theorem orthogonal_of_gram_nonneg {n n' y : M.F} (hn : Filtration2.IsOpposite n n') (h1 : 0 ≤ pairing2 y n)
    (h2 : 0 ≤ pairing2 y n') : Orthogonal2 n n' y := by
  have := hn.inner_add_inner_nonpos y; unfold Orthogonal2; linarith

variable (B : TransportedFamily p M)

abbrev ratio_scalar_descends (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projectiveVector s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projectiveForm2 s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordForm2 p 0) ⊞₂ B.H γ (coordForm2 p 1)

def coordinateSetoid (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (ratio_scalar_descends B γ s ⊞₂ hyp B γ s)

abbrev transferFiltration (x : B.M₀.F) : M.F := FiniteRankModel.mapFiltration B.φ (B.size2 Unit) x

private theorem transfer_box (x y : B.M₀.F) : transferFiltration B (x ⊞₂ y) = transferFiltration B x ⊞₂ transferFiltration B y :=
  FiniteRankModel.isoTransfer_add _ _ x y

private theorem transfer_smul4 (t : ℝ≥0) (x : B.M₀.F) : transferFiltration B (t • x) = t • transferFiltration B x :=
  FiniteRankModel.isoTransfer_smul _ _ t x

include B in
theorem mass_eq_one : M.mass2 = 1 := TransportedFamily.lattice_unitDim_eq B

variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem filtration_eq_of_steps (d) : B.F γ d = transferFiltration B ((B.B.weight3 ⟨γ, hγ⟩).F d) := by
  unfold TransportedFamily.F; exact dite_eq_left hγ

theorem H_eq_map_weight (φ) : B.H γ φ = transferFiltration B ((B.B.weight3 ⟨γ, hγ⟩).H φ) := by
  unfold TransportedFamily.H; exact dite_eq_left hγ

theorem V_eq_box_line : V B γ = transferFiltration B (B.B.weight3 ⟨γ, hγ⟩).V := by
  rw [V, filtration_eq_of_steps B hγ, filtration_eq_of_steps B hγ, ← transfer_box]; rfl

theorem V_prime_eq_map_weight : V' B γ = transferFiltration B (B.B.weight3 ⟨γ, hγ⟩).V' := by
  rw [V', H_eq_map_weight B hγ, H_eq_map_weight B hγ, ← transfer_box]; rfl

theorem midpoint_eq_of_admissible (s) : coordinateSetoid B γ s = transferFiltration B ((B.B.weight3 ⟨γ, hγ⟩).coordinateSetoid s) := by
  rw [coordinateSetoid, EquivariantFiltrationPair.coordinateSetoid, transfer_smul4, transfer_box, ← filtration_eq_of_steps B hγ, ← H_eq_map_weight B hγ]

theorem opposite_V : Filtration2.IsOpposite (V B γ) (V' B γ) := by
  rw [V_eq_box_line B hγ, V_prime_eq_map_weight B hγ]; exact FiniteRankModel.isoTransfer_equiv _ _ (EquivariantFiltrationPair.opposite_V _)

theorem opposite_projective_midpoints2 (h : s ≠ t) : Filtration2.IsOpposite (coordinateSetoid B γ s) (coordinateSetoid B γ t) := by
  rw [midpoint_eq_of_admissible B hγ, midpoint_eq_of_admissible B hγ]; exact FiniteRankModel.isoTransfer_equiv _ _ (EquivariantFiltrationPair.opposite_projective_midpoints _ h)

theorem midpoint_box_half_plane (s) : coordinateSetoid B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = ratio_scalar_descends B γ s ∧
    coordinateSetoid B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [midpoint_eq_of_admissible B hγ, V_eq_box_line B hγ, V_prime_eq_map_weight B hγ, ratio_scalar_descends, hyp, filtration_eq_of_steps B hγ, H_eq_map_weight B hγ, ← transfer_smul4, ← transfer_box,
    ← transfer_smul4, ← transfer_box, (EquivariantFiltrationPair.midpoint_box_half_plane _ s).1, (EquivariantFiltrationPair.midpoint_box_half_plane _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem orthogonal_plane_pair (s) : Orthogonal2 (V B γ) (V' B γ) (coordinateSetoid B γ' s) ∧ Orthogonal2 (V B γ) (V' B γ) (ratio_scalar_descends B γ' s) ∧
    Orthogonal2 (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.realizations_compatible ⟨γ', hγ'⟩ ⟨γ, hγ⟩).cancels_plane_projective_values s
  have k : ∀ {a}, Filtration2.CancelsOnSteps (B.B.weight3 ⟨γ, hγ⟩).V (B.B.weight3 ⟨γ, hγ⟩).V' a →
      Orthogonal2 (V B γ) (V' B γ) (transferFiltration B a) := fun h => ((opposite_V B hγ).compatible_iff_inner_add_eq_zero _).1 <| by
    rw [V_eq_box_line B hγ, V_prime_eq_map_weight B hγ]; exact (mapFiltration_cancelsOnSteps_iff B.φ (B.size2 Unit)).2 h
  rw [midpoint_eq_of_admissible B hγ', ratio_scalar_descends, hyp, filtration_eq_of_steps B hγ', H_eq_map_weight B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem plane_pair_eq_projective_sums (h : s ≠ t) :
    V B γ = ratio_scalar_descends B γ s ⊞₂ ratio_scalar_descends B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (orthogonal_plane_pair B hγ hγ u).1
  have hz : coordinateSetoid B γ s ⊞₂ coordinateSetoid B γ t = 0 := opposite_projective_midpoints2 B hγ h
  constructor
  · rw [← (midpoint_box_half_plane B hγ s).1, ← (midpoint_box_half_plane B hγ t).1, box_translates_of_additivity (V B γ) _ _
      (Orthogonal2.inner_box_of_compatible (opposite_V B hγ) (pr s) (pr t)), hz, zero_box, add_halves, one_smul]
  · rw [← (midpoint_box_half_plane B hγ s).2, ← (midpoint_box_half_plane B hγ t).2, box_translates_of_additivity (V' B γ) _ _
      (Orthogonal2.inner_box_of_compatible ((box_comm _ _).trans (opposite_V B hγ)) (pr s).symm (pr t).symm), hz,
      zero_box, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem gram_point_point (s t) :
    pairing2 (ratio_scalar_descends B γ s) (ratio_scalar_descends B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact TransportedFamily.gram_F_F_same B hγ hγ' (projective_vector_ne_zero s)
  · exact TransportedFamily.gram_F_F_indep B hγ hγ' (projectiveVectors_independent hst)

theorem gram_point_hyp (s t) :
    pairing2 (ratio_scalar_descends B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact TransportedFamily.gram_F_H_of_eq_zero B hγ hγ' (admissible_projectiveForm s) (projective_vector_ne_zero s) (projectiveForm_vector_eq_zero s)
  · exact TransportedFamily.gram_F_H_of_ne_zero B hγ hγ' (admissible_projectiveForm t) (projectiveForm_vector_ne_zero (Ne.symm hst))

theorem gram_hyp_hyp (s t) :
    pairing2 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact TransportedFamily.gram_H_H_same B hγ hγ' (admissible_projectiveForm s)
  · exact TransportedFamily.gram_H_H_indep B hγ hγ' (admissible_projectiveForm s) (admissible_projectiveForm t) (projectiveForms_independent hst)

theorem projective_grams_zero_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : pairing2 (ratio_scalar_descends B γ s) (ratio_scalar_descends B γ' t) = 0 ∧
    pairing2 (ratio_scalar_descends B γ s) (hyp B γ' t) = 0 ∧ pairing2 (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [gram_point_point B hγ hγ', gram_point_hyp B hγ hγ', gram_hyp_hyp B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def SlotIndex (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ pairing2 y (ratio_scalar_descends B γ s) ∧ 0 ≤ pairing2 y (hyp B γ s)

variable {B} {y y' : M.F}

theorem nonneg_grams_of_cancelled (h : B.isCancelledAll y) : SlotIndex B γ y := fun s =>
  ⟨le_of_eq ((TransportedFamily.isCancelledAll.weight3 h hγ).1 _ (projective_vector_ne_zero s)).symm,
    le_of_eq ((TransportedFamily.isCancelledAll.weight3 h hγ).2.1 _ (admissible_projectiveForm s)).symm⟩

include hγ' in
theorem nonneg_grams_point_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : SlotIndex B γ' (ratio_scalar_descends B γ s) := fun t =>
  ⟨le_of_eq (projective_grams_zero_of_disjoint B hγ hγ' h0 s t).1.symm,
    le_of_eq (projective_grams_zero_of_disjoint B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem SlotIndex.box (h : SlotIndex B γ y) (h' : SlotIndex B γ y') : SlotIndex B γ (y ⊞₂ y') := fun s => by
  rw [inner_comm, inner_comm _ (hyp B γ s)]
  exact ⟨gram_box_nonneg (by rw [inner_comm]; exact (h s).1) (by rw [inner_comm]; exact (h' s).1),
    gram_box_nonneg (by rw [inner_comm]; exact (h s).2) (by rw [inner_comm]; exact (h' s).2)⟩

omit hγ in
private theorem gram_midpoint_nonneg (h : SlotIndex B γ y) (s : OnePoint (ZMod p)) : 0 ≤ pairing2 y (coordinateSetoid B γ s) := by
  rw [coordinateSetoid, inner_smul_right2]; exact mul_nonneg (by positivity) (gram_box_nonneg (h s).1 (h s).2)

omit hγ in
private theorem embedding_coe_zero :
    embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [embed2]

omit hγ in
private theorem embedding_coe_one :
    embed2 (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [embed2]

omit hγ in
private theorem embedding_infty :
    embed2 (K := PrimeFieldClosure p) p OnePoint.infty = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := rfl

theorem SlotIndex.orthogonal_plane_pair (h : SlotIndex B γ y) : Orthogonal2 (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := plane_pair_eq_projective_sums B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine orthogonal_of_gram_nonneg (opposite_V B hγ) ?_ ?_
  · rw [hV]; exact gram_box_nonneg (h _).1 (h _).1
  · rw [hV']; exact gram_box_nonneg (h _).2 (h _).2

theorem SlotIndex.orthogonal_point_hyp (h : SlotIndex B γ y) (hst : t ≠ s) : Orthogonal2 (ratio_scalar_descends B γ s) (hyp B γ t) y :=
  orthogonal_of_gram_nonneg (TransportedFamily.of_equiv2 B hγ (admissible_projectiveForm t) (projectiveForm_vector_ne_zero hst)) (h s).1 (h t).2

theorem SlotIndex.cancels_projective_midpoints (h : SlotIndex B γ y) (hst : s ≠ t) : Filtration2.CancelsOnSteps (coordinateSetoid B γ s) (coordinateSetoid B γ t) y :=
  (opposite_projective_midpoints2 B hγ hst).compatible_iff_params_ok.2
    (orthogonal_of_gram_nonneg (opposite_projective_midpoints2 B hγ hst) (gram_midpoint_nonneg h s) (gram_midpoint_nonneg h t))

open Classical in
theorem isProjectiveTripleExtension_of_indicator {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    IsProjectiveTripleExtension p fun v => coordinateSetoid B γ (Function.invFun (embed2 p) v) := by
  refine ⟨fun s s' h => by simpa only [invFun_projective_embedding] using opposite_projective_midpoints2 B hγ h, fun s => ?_⟩
  have hT : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
      Finset (OnePoint (PrimeFieldClosure p))) = Finset.map (embed2 p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [embed2]
  have h3 := EquivariantFiltrationPair.IsExtremal.residue_zero_iff_exists_nsmul B.mass (B.B.indicatorProfile I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, invFun_projective_embedding, midpoint_eq_of_admissible B hγ, ← h3]
  simp only [midpoint_eq_of_admissible B hγ]
  exact supportFiberLimit_map p _ _ _ B.φ (B.size2 Unit)

theorem SlotIndex.cancelsOnTriple_midpoints (h : SlotIndex B γ y) : cancelsOnTriple (fun v => coordinateSetoid B γ (Function.invFun (embed2 p) v)) y := by
  have hZeroNeOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [cancelsOnTriple, ← embedding_coe_zero, ← embedding_coe_one, ← embedding_infty, invFun_projective_embedding]
  exact ⟨h.cancels_projective_midpoints hγ hZeroNeOne, h.cancels_projective_midpoints hγ (OnePoint.coe_ne_infty 0),
    h.cancels_projective_midpoints hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem box_smul_swap_of_orthogonal {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hy : Orthogonal2 n n' y) (hy' : Orthogonal2 n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [box_comm y y', Orthogonal2.box_assoc2 (smul_box_eq_zero hn c) (hy'.smul_left2 c) (hy.smul_left2 c), box_comm y']

theorem fibreInterp_scaled_indicator_add {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, SlotIndex B γ (y v))
    (s) : fibreInterp p N (fun v => ω • ratio_scalar_descends B γ v ⊞₂ y v) s =
      ((N.card * ω - uniformLimitDensity N ω) / 2) • V B γ ⊞₂ uniformLimitDensity N ω • ratio_scalar_descends B γ (squareInterp N ω s) ⊞₂ fibreInterp p N y s := by
  have of_equiv2 := opposite_V B hγ
  have hDiagLeft := fun v => (orthogonal_plane_pair B hγ hγ v).1
  have hShiftEq : ∀ v ∈ N, ω • ratio_scalar_descends B γ v ⊞₂ y v = (ω • coordinateSetoid B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v hWitness => by
      rw [← (midpoint_box_half_plane B hγ v).1, smul_box, smul_smul]
      exact box_smul_swap_of_orthogonal of_equiv2 ((hDiagLeft v).smul ω) ((hy v hWitness).orthogonal_plane_pair hγ) _
  have hFibreInterpEq : fibreInterp p N (fun v => ω • coordinateSetoid B γ v ⊞₂ y v) s =
      uniformLimitDensity N ω • coordinateSetoid B γ (squareInterp N ω s) ⊞₂ fibreInterp p N y s := by
    have := support_fiber_limit_weighted_add p (mass_eq_one B) (isProjectiveTripleExtension_of_indicator hγ hI) N
      (fun v => y (Function.invFun (embed2 p) v))
      (fun v hWitness => by rw [invFun_projective_embedding]; exact (hy v hWitness).cancelsOnTriple_midpoints hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [invFun_projective_embedding] at this
  have hd : uniformLimitDensity N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using limitDensity_le_sum N (fun _ => ω)
  have hk : uniformLimitDensity N ω * (1 / 2) + (N.card * ω - uniformLimitDensity N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [projective_op_congr N s hShiftEq,
    fibre_interp_box_const_smul N s of_equiv2 (fun v hWitness => Orthogonal2.box of_equiv2 ((hDiagLeft v).smul ω) ((hy v hWitness).orthogonal_plane_pair hγ)), hFibreInterpEq,
    ← (midpoint_box_half_plane B hγ _).1, smul_box, smul_smul, box_comm _ (_ • coordinateSetoid B γ _ ⊞₂ _),
    (((hDiagLeft _).smul _).box_smul_add_and_cancel of_equiv2 _ _).1, hk,
    box_smul_swap_of_orthogonal of_equiv2 ((hDiagLeft _).smul _) (orthogonal_fibre_interp N s of_equiv2 fun v hWitness => (hy v hWitness).orthogonal_plane_pair hγ)]

end AuxiliaryTheory.PrimeCoordinates.ImportedGap
