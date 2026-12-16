/- Reading edition
Proves norm, map, and GL(2, ZMod p) formulas for primeFieldInterp and gradedJetSpace.
With IsOpposite and CancelsOnSteps, proves pairing sums and shift cancellation.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldPencilPoints
public import P.PrimeCoordinates.P.PlaneCurveFiltrationData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K}
namespace VectorJetEstimates

section PrimeProjectiveLine
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem sum_const_prime_projective_line (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_prime_projective_line, nsmul_eq_mul]; push_cast; rfl
theorem extend_apply_projective_embedding (z : OnePoint (ZMod p) → M.F) (s) : extendProjectiveFamily p z (embed2 (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (embed2 p).injective s)
theorem sum_prime_projective_image {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ primeFieldProjectivePoints p K, F v = ∑ s, F (embed2 p s) := Finset.sum_map _ _ _
theorem forall_mem_prime_projective_image {P : OnePoint K → Prop} (h : ∀ s, P (embed2 p s)) : ∀ v ∈ primeFieldProjectivePoints p K, P v := fun v hWitness => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hWitness
  exact h s
theorem projective_embedding_zero : embed2 p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [embed2]
theorem projective_embedding_infty : embed2 p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem projective_embedding_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    embed2 (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • embed2 (K := K) p s := OnePoint.map_smul _ γ s
end PrimeProjectiveLine

variable (z z' : OnePoint (ZMod p) → M.F)
theorem projective_sum_eq_support_limit : primeFieldInterp z = projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) := rfl
theorem generic_fiber_projective_sum (t : OnePoint K) : (primeFieldInterp z).eval2 t = projectiveStar z t := generic_fiber_projective_limit ..
theorem projective_sum_realizes_score : ProjectiveFiltration.IsSupportingFiltration (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) (primeFieldInterp z) := projective_limit_condition ..
theorem norm_projective_sum : norm2 (primeFieldInterp z) = projectiveStarNorm z := norm_projective_limit_eq_fiber ..
theorem filtration_score_eq_sum_sub_degree (ξ : FrobeniusProjectiveFiltration p M) :
    ProjectiveFiltration.filtrationScore (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) ξ = ∑ s, ProjectiveFiltration.localPairing (embed2 p s) (z s) ξ - ξ.degree4 := by
  simp only [ProjectiveFiltration.filtrationScore, sum_prime_projective_image, extend_apply_projective_embedding]
theorem dist_projective_sum_le : dist (primeFieldInterp z) (primeFieldInterp z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_prime_projective_image, extend_apply_projective_embedding] using (projective_sum_realizes_score z).dist_le2 (projective_sum_realizes_score z')
theorem fiber_norm_le_sum_norm : projectiveStarNorm z ≤ ∑ s, norm2 (z s) := by
  simpa only [sum_prime_projective_image, extend_apply_projective_embedding] using! norm_supportFiberLimit_le p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) OnePoint.infty
theorem fiber_norm_le_add_sum_dist : projectiveStarNorm z ≤ projectiveStarNorm z' + ∑ s, dist (z s) (z' s) := by
  rw [← norm_projective_sum, ← norm_projective_sum]
  unfold norm2
  linarith [dist_projective_sum_le z z', dist_triangle (primeFieldInterp z) (primeFieldInterp z') 0]
theorem first_moment_fiber_eq_sum (t : OnePoint K) : (projectiveStar z t).firstMoment = ∑ s, (z s).firstMoment := by
  simpa only [sum_prime_projective_image, extend_apply_projective_embedding] using! firstMoment_supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) t
theorem sum_gram_le_gram_constant_lift (y : M.F) : ∑ s, pairing2 (z s) y ≤ pairing2 (primeFieldInterp z) (ProjectiveFiltration.constantLift _ y) := by
  have fin : (ProjectiveFiltration.constantLift (FrobeniusData.ofCharP K p) y).HasFiniteDegree2 := by rw [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]; exact ENNReal.zero_ne_top
  simpa only [ProjectiveFiltration.filtrationScore_constantLift, sum_prime_projective_image, extend_apply_projective_embedding, inner_comm (ProjectiveFiltration.constantLift _ y)] using (projective_sum_realizes_score z).le _ fin
theorem projective_sum_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) :
    primeFieldInterp (fun s => FiniteRankModel.mapFiltration φ hφ (z s)) = (primeFieldInterp z).hom φ hφ := projective_limit_map_filtration p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) φ hφ
theorem projective_sum_change_coordinates [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    primeFieldInterp (fun s => z (γ • s)) = (primeFieldInterp z).changeCoordinates (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (primeFieldProjectivePoints p K).image (γ' • ·) = primeFieldProjectivePoints p K := by
    refine Finset.eq_of_subset_of_card_le (fun v hWitness => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hWitness
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, projective_embedding_smul γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine ProjectiveFiltration.ext_eval _ _ fun t => ?_
  rw [ProjectiveFiltration.generic_fiber_change_coordinates, projective_sum_eq_support_limit, projective_sum_eq_support_limit, generic_fiber_projective_limit, generic_fiber_projective_limit, ← supportFiberLimit_GL_invariant p _ _ t γ', image]
  refine supportFiberLimit_congr p _ _ _ _ (forall_mem_prime_projective_image fun s => ?_)
  have : γ'⁻¹ • embed2 (K := K) p s = embed2 p (γ⁻¹ • s) := by rw [projective_embedding_smul, map_inv]
  rw [this, extend_apply_projective_embedding, extend_apply_projective_embedding, smul_inv_smul]
theorem projective_sum_add_const_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (t : ℝ≥0) :
    primeFieldInterp (fun s => z s ⊞₂ t • n) = primeFieldInterp z ⊞₂ ProjectiveFiltration.constantLift _ (((p + 1) * t) • n) := by
  have := projective_limit_add_cancelling_smul p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) hn (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact hk s) fun _ => t
  rw [sum_prime_projective_image, Finset.sum_const, Finset.card_univ, card_prime_projective_line, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem fiber_add_const_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    projectiveStar (fun s => z s ⊞₂ t • n) v = projectiveStar z v ⊞₂ ((p + 1) * t) • n := by
  have := support_fiber_add_smul p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) v hn (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact hk s) fun _ => t
  rw [sum_prime_projective_image, Finset.sum_const, Finset.card_univ, card_prime_projective_line, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem projectiveStarNorm_gl_invariant (γ : GL (Fin 2) (ZMod p)) : projectiveStarNorm (fun s => z (γ • s)) = projectiveStarNorm z := by
  classical
  have h := ((primeFieldInterp z).change_coordinates_pairing_formulas (primeFieldInterp z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [inner_self, inner_self, ← projective_sum_change_coordinates, norm_projective_sum, norm_projective_sum] at h
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h
theorem fiber_norm_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) :
    projectiveStarNorm (fun s => FiniteRankModel.mapFiltration φ hφ (z s)) = projectiveStarNorm z := by
  rw [projectiveStarNorm, ← generic_fiber_projective_sum, projective_sum_map, ProjectiveFiltration.generic_fiber_hom, norm_mapFiltration, generic_fiber_projective_sum, projectiveStarNorm]

omit [Infinite K] in
theorem pushforward_eq_of_cancels_on_steps (c : CellDecomposition M) {y : M.F} (h : Filtration2.CancelsOnSteps c.z c.z' y) : c.pushforward2.toFiltration3 y = y :=
  Filtration2.ext (funext fun t => c.cellSplit_of_isCellSplit (h t))
omit [Infinite K] in
theorem exists_cellDecomposition_map (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) :
    ∃ c' : CellDecomposition N, c'.z = FiniteRankModel.mapFiltration φ hφ c.z ∧ c'.z' = FiniteRankModel.mapFiltration φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (mapFiltration_isOpposite_iff φ hφ).2 c.isOpposite, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem pushforward_filtration_map (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') (y : M.F) :
    FiniteRankModel.mapFiltration φ hφ (c.pushforward2.toFiltration3 y) = c'.pushforward2.toFiltration3 (FiniteRankModel.mapFiltration φ hφ y) := by
  have constantLift : (ProjectiveFiltration.constantLift (FrobeniusData.one2 K) y).hom φ hφ = ProjectiveFiltration.constantLift _ (FiniteRankModel.mapFiltration φ hφ y) :=
    ProjectiveFiltration.ext_eval _ _ fun s => by rw [ProjectiveFiltration.generic_fiber_hom, ProjectiveFiltration.eval_constantLift, ProjectiveFiltration.eval_constantLift]
  rw [← ProjectiveFiltration.gradedJetSpace_constantLift (Λ := FrobeniusData.one2 K) 0 OnePoint.infty c, ← ProjectiveFiltration.gradedJetSpace_constantLift (Λ := FrobeniusData.one2 K) 0 OnePoint.infty c',
    ← constantLift, ProjectiveFiltration.gradedJetSpace_map _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : CellDecomposition M)
theorem graded_jet_space_change_coordinates (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (primeFieldInterp fun s => z (γ • s)).gradedJetSpace j (embed2 p u) c = (primeFieldInterp z).gradedJetSpace j (embed2 p (γ • u)) c := by
  classical
  rw [projective_sum_change_coordinates, ProjectiveFiltration.gradedJetSpace_changeCoordinates, projective_embedding_smul]
theorem graded_jet_space_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
    (c' : CellDecomposition N) (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    FiniteRankModel.mapFiltration φ hφ ((primeFieldInterp z).gradedJetSpace j s c) = (primeFieldInterp fun s => FiniteRankModel.mapFiltration φ hφ (z s)).gradedJetSpace j s c' := by
  rw [projective_sum_map, ProjectiveFiltration.gradedJetSpace_map _ _ _ c φ hφ c' hz hz']
theorem graded_jet_space_law_eq_fiber_law : ((primeFieldInterp z).gradedJetSpace j s c).marginalMeasure = (projectiveStar z OnePoint.infty).marginalMeasure := by
  rw [ProjectiveFiltration.distribution_gradedJetSpace, ← generic_fiber_projective_sum, ProjectiveFiltration.measure_eval]
theorem norm_graded_jet_space_eq_fiber_norm : norm2 ((primeFieldInterp z).gradedJetSpace j s c) = projectiveStarNorm z := by rw [ProjectiveFiltration.norm_gradedJetSpace, norm_projective_sum]
variable {c}
omit [Algebra (ZMod p) K] in
theorem gram_constant_lift_le_gram_jet (ξ : FrobeniusProjectiveFiltration p M) {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) :
    pairing2 ξ (ProjectiveFiltration.constantLift _ y) ≤ pairing2 (ξ.gradedJetSpace j s c) y := by
  have := ξ.inner_le_gradedJetSpace (ProjectiveFiltration.constantLift _ y) j s c
  rwa [ProjectiveFiltration.gradedJetSpace_constantLift, pushforward_eq_of_cancels_on_steps c hy] at this
theorem sum_gram_le_gram_jet {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) : ∑ s, pairing2 (z s) y ≤ pairing2 ((primeFieldInterp z).gradedJetSpace j s c) y :=
  (sum_gram_le_gram_constant_lift z y).trans (gram_constant_lift_le_gram_jet j s _ hy)
variable {z} {n n' : M.F}
theorem jet_gram_eq_sum_and_orthogonal (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (h₁ : Filtration2.CancelsOnSteps c.z c.z' n)
    (h₂ : Filtration2.CancelsOnSteps c.z c.z' n') : pairing2 ((primeFieldInterp z).gradedJetSpace j s c) n = ∑ s, pairing2 (z s) n ∧
      pairing2 (primeFieldInterp z) (ProjectiveFiltration.constantLift _ n) = ∑ s, pairing2 (z s) n ∧ PairingSumZero n n' ((primeFieldInterp z).gradedJetSpace j s c) := by
  have sum : ∑ s, pairing2 (z s) n + ∑ s, pairing2 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.compatible_iff_inner_add_eq_zero _).1 (hk s)
  have := hn.inner_add_inner_nonpos ((primeFieldInterp z).gradedJetSpace j s c)
  have := sum_gram_le_gram_constant_lift z n
  have := gram_constant_lift_le_gram_jet j s (primeFieldInterp z) h₁
  have := sum_gram_le_gram_jet z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [PairingSumZero]; linarith
theorem graded_jet_space_shift_cancel (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (h₁ : Filtration2.CancelsOnSteps c.z c.z' n)
    (h₂ : Filtration2.CancelsOnSteps c.z c.z' n') (t : ℝ≥0) :
    (primeFieldInterp fun s => z s ⊞₂ t • n).gradedJetSpace j s c ⊞₂ ((p + 1) * t) • n' = (primeFieldInterp z).gradedJetSpace j s c := by
  obtain ⟨e₁, e₂, par⟩ := jet_gram_eq_sum_and_orthogonal j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have hSmulRelation : Filtration2.CancelsOnSteps c.z c.z' (r • n) := (c.isOpposite.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.smul ((c.isOpposite.compatible_iff_inner_add_eq_zero _).1 h₁) r)
  have constantLift : (ProjectiveFiltration.constantLift (FrobeniusData.ofCharP K p) (r • n)).gradedJetSpace j s c = r • n := by rw [ProjectiveFiltration.gradedJetSpace_constantLift, pushforward_eq_of_cancels_on_steps c hSmulRelation]
  have box : ProjectiveFiltration.gradedJetSpace (primeFieldInterp z ⊞₂ ProjectiveFiltration.constantLift _ (r • n)) j s c =
      (primeFieldInterp z).gradedJetSpace j s c ⊞₂ (ProjectiveFiltration.constantLift (FrobeniusData.ofCharP K p) (r • n)).gradedJetSpace j s c := by
    refine Filtration2.map_box_of_inner_eq _ _ _ _ _ ?_
    change pairing2 ((primeFieldInterp z).gradedJetSpace j s c) ((ProjectiveFiltration.constantLift (FrobeniusData.ofCharP K p) (r • n)).gradedJetSpace j s c) = _
    rw [constantLift, ProjectiveFiltration.constantLift_smul, inner_smul_right2, inner_smul_right2, e₁, e₂]
  rw [projective_sum_add_const_smul z hn hk, box, constantLift]
  exact PairingSumZero.box_add_cancel_of_orthogonal (smul_box_eq_zero hn r) (par.smul_left2 r)

end VectorJetEstimates
end AuxiliaryTheory.PrimeCoordinates
