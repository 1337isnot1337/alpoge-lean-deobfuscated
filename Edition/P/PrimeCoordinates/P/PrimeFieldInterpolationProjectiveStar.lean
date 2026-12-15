/- Reading edition
Counts p+1 points on the projective line over ZMod p and relates prime-field interpolation
to projective star norms. Proves realization, Lipschitz and triangle bounds, equivariance
under GL2 and homomorphisms, and shift formulas.
-/

module

public import P.PrimeCoordinates.I.IncidentLinesAndPrimeFieldInterpolation
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K}
namespace Analytic4

section Branching
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem sum_const_prime_projective_line (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_prime_projective_line, nsmul_eq_mul]; push_cast; ring
theorem extend_apply_projective_embedding (z : OnePoint (ZMod p) → M.F) (s) : extendProjectiveFamily p z (embed2 (K := K) p s) = z s := by
  simp only [extendProjectiveFamily]; rw [Function.leftInverse_invFun (embed2 (K := K) p).injective s]
theorem sum_prime_projective_image {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ primeFieldProjectivePoints p K, F v = ∑ s, F (embed2 p s) :=
  Finset.sum_map _ _ _
theorem forall_mem_prime_projective_image {P : OnePoint K → Prop} (h : ∀ s, P (embed2 p s)) : ∀ v ∈ primeFieldProjectivePoints p K, P v :=
  fun _ hWitness => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hWitness; exact h s
theorem projective_embedding_zero : embed2 p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem projective_embedding_infty : embed2 p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem smul_compatibility [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    embed2 (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • embed2 (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_primeFieldProjectivePoints : (primeFieldProjectivePoints p K).card = p + 1 := by
  simp only [primeFieldProjectivePoints, Finset.card_map, Finset.card_univ, card_prime_projective_line]
end Branching

variable (z z' : OnePoint (ZMod p) → M.F)
theorem projective_sum_eq_support_limit : primeFieldInterp z = projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) := rfl
theorem generic_fiber_projective_sum (t : OnePoint K) : (primeFieldInterp z).eval2 t = projectiveStar z t := generic_fiber_projective_limit p _ _ t
theorem projective_sum_realizes_score : ProjectiveFiltration.IsSupportingFiltration (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) (primeFieldInterp z) := projective_limit_condition p _ _
theorem norm_projective_sum : norm2 (primeFieldInterp z) = projectiveStarNorm z := norm_projective_limit_eq_fiber p _ _ OnePoint.infty
theorem filtration_score_eq_sum_sub_degree (ξ : FrobeniusProjectiveFiltration p M) :
    ProjectiveFiltration.filtrationScore (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) ξ = ∑ s, ProjectiveFiltration.localPairing (embed2 p s) (z s) ξ - ξ.degree4 := by
  unfold ProjectiveFiltration.filtrationScore; rw [sum_prime_projective_image]; simp only [extend_apply_projective_embedding]
theorem dist_projective_sum_le : dist (primeFieldInterp z) (primeFieldInterp z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_prime_projective_image, extend_apply_projective_embedding] using (projective_sum_realizes_score z).dist_le2 (projective_sum_realizes_score z')
theorem fiber_norm_le_sum_norm : projectiveStarNorm z ≤ ∑ s, norm2 (z s) := by
  have h := norm_supportFiberLimit_le p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) OnePoint.infty
  simp only [sum_prime_projective_image, extend_apply_projective_embedding] at h; exact h
theorem fiber_norm_le_add_sum_dist : projectiveStarNorm z ≤ projectiveStarNorm z' + ∑ s, dist (z s) (z' s) := by
  rw [← norm_projective_sum z, ← norm_projective_sum z']; unfold norm2
  linarith [dist_triangle (primeFieldInterp z) (primeFieldInterp z') 0, dist_projective_sum_le z z']
theorem first_moment_fiber_eq_sum (t : OnePoint K) : (projectiveStar z t).mean2 = ∑ s, (z s).mean2 := by
  have h := firstMoment_supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) t
  simp only [sum_prime_projective_image, extend_apply_projective_embedding] at h; exact h
theorem sum_gram_le_gram_constant_lift (y : M.F) : ∑ s, pairing2 (z s) y ≤ pairing2 (primeFieldInterp z) (ProjectiveFiltration.constantLift _ y) := by
  have h := (projective_sum_realizes_score z).le (ProjectiveFiltration.constantLift _ y) (by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift])
  rw [ProjectiveFiltration.filtrationScore_constantLift, sum_prime_projective_image] at h; simp only [extend_apply_projective_embedding] at h
  exact h.trans_eq (inner_comm _ _)
theorem projective_sum_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) :
    primeFieldInterp (fun s => FiniteRankModel.mapFiltration φ hφ (z s)) = (primeFieldInterp z).hom φ hφ :=
  projective_limit_map_filtration p _ _ φ hφ
theorem projective_sum_change_coordinates [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    primeFieldInterp (fun s => z (γ • s)) = (primeFieldInterp z).changeCoordinates (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine ProjectiveFiltration.ext_genericFiber _ _ fun t => ?_
  rw [ProjectiveFiltration.generic_fiber_change_coordinates, generic_fiber_projective_sum, generic_fiber_projective_sum]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • embed2 (K := K) p u = embed2 p (γ⁻¹ • u) := fun u => by rw [smul_compatibility, map_inv]
  have hImageEq : (primeFieldProjectivePoints p K).image (γ' • ·) = primeFieldProjectivePoints p K := by
    ext v
    simp only [primeFieldProjectivePoints, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, hWitness⟩ => ⟨γ • u, by rw [smul_compatibility, hu, hWitness]⟩,
      fun ⟨u, hu⟩ => ⟨embed2 p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← smul_compatibility, smul_inv_smul, hu]⟩⟩
  have h := supportFiberLimit_GL_invariant p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun s => z (γ • s)) t γ'
  rw [hImageEq] at h
  refine h.symm.trans (supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hWitness
  rw [hinv, extend_apply_projective_embedding, smul_inv_smul]; exact (extend_apply_projective_embedding z u).symm
theorem projective_sum_add_const_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (t : ℝ≥0) :
    primeFieldInterp (fun s => z s ⊞₂ t • n) = primeFieldInterp z ⊞₂ ProjectiveFiltration.constantLift _ (((p + 1) * t) • n) := by
  have h := projective_limit_add_cancelling_smul p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) hn
    (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_primeFieldProjectivePoints, nsmul_eq_mul] at h; push_cast at h; exact h
theorem fiber_add_const_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    projectiveStar (fun s => z s ⊞₂ t • n) v = projectiveStar z v ⊞₂ ((p + 1) * t) • n := by
  have h := support_fiber_add_smul p (primeFieldProjectivePoints p K) (extendProjectiveFamily p z) v hn
    (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_primeFieldProjectivePoints, nsmul_eq_mul] at h; push_cast at h; exact h
theorem projectiveStarNorm_gl_invariant (γ : GL (Fin 2) (ZMod p)) : projectiveStarNorm (fun s => z (γ • s)) = projectiveStarNorm z :=
  PrimeCoordinates.projectiveStarNorm_gl_invariant γ z
theorem fiber_norm_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) :
    projectiveStarNorm (fun s => FiniteRankModel.mapFiltration φ hφ (z s)) = projectiveStarNorm z :=
  projectiveStarNorm_map φ hφ z

omit [Infinite K] in
theorem pushforward_eq_of_cancels_on_steps (c : CellDecomposition M) {y : M.F} (h : Filtration2.CancelsOnSteps c.z c.z' y) : c.pushforward2.toFiltration3 y = y :=
  Filtration2.ext_of_dense dense_univ fun a _ => by rw [FiniteRankModel.DimensionPreservingMap.toFiltration_step]; exact c.cellClosure_of_isCellSplit (h a)
omit [Infinite K] in
theorem pushforward_map_compatibility (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) :
    ∃ c' : CellDecomposition N, c'.z = FiniteRankModel.mapFiltration φ hφ c.z ∧ c'.z' = FiniteRankModel.mapFiltration φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨FiniteRankModel.mapFiltration φ hφ c.z, FiniteRankModel.mapFiltration φ hφ c.z', c.R, FiniteRankModel.isoTransfer_equiv φ hφ c.of_equiv2,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [FiniteRankModel.isoTransfer_step]
  · rw [h₁ a]
  · rw [h₂, SubmoduleModel.Hom.app_top]
  · rw [h₃, SubmoduleModel.Hom.app_bot]
theorem pushforward_filtration_map (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') (y : M.F) :
    FiniteRankModel.mapFiltration φ hφ (c.pushforward2.toFiltration3 y) = c'.pushforward2.toFiltration3 (FiniteRankModel.mapFiltration φ hφ y) := by
  have e : (ProjectiveFiltration.constantLift (FrobeniusData.one2 K) y).hom φ hφ = ProjectiveFiltration.constantLift _ (FiniteRankModel.mapFiltration φ hφ y) :=
    Filtration2.ext (funext fun _ => rfl)
  have h := ProjectiveFiltration.gradedJetSpace_map (ProjectiveFiltration.constantLift (FrobeniusData.one2 K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, ProjectiveFiltration.gradedJetSpace_constantLift, ProjectiveFiltration.gradedJetSpace_constantLift, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : CellDecomposition M)
theorem graded_jet_space_change_coordinates (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (primeFieldInterp fun s => z (γ • s)).gradedJetSpace j (embed2 p u) c = (primeFieldInterp z).gradedJetSpace j (embed2 p (γ • u)) c := by
  classical
  rw [projective_sum_change_coordinates, ProjectiveFiltration.gradedJetSpace_changeCoordinates, smul_compatibility]
theorem graded_jet_space_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
    (c' : CellDecomposition N) (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    FiniteRankModel.mapFiltration φ hφ ((primeFieldInterp z).gradedJetSpace j s c) =
      (primeFieldInterp fun s => FiniteRankModel.mapFiltration φ hφ (z s)).gradedJetSpace j s c' := by
  rw [projective_sum_map z φ hφ, ProjectiveFiltration.gradedJetSpace_map _ _ _ _ φ hφ c' hz hz']
theorem graded_jet_space_law_eq_fiber_law : ((primeFieldInterp z).gradedJetSpace j s c).extendedGroupLaw = (projectiveStar z OnePoint.infty).extendedGroupLaw := by
  rw [ProjectiveFiltration.distribution_gradedJetSpace, ← generic_fiber_projective_sum, ProjectiveFiltration.measure_genericFiber]
theorem norm_graded_jet_space_eq_fiber_norm : norm2 ((primeFieldInterp z).gradedJetSpace j s c) = projectiveStarNorm z := by
  rw [ProjectiveFiltration.norm_gradedJetSpace, norm_projective_sum]
variable {c}
omit [Algebra (ZMod p) K] in
theorem gram_constant_lift_le_gram_jet (ξ : FrobeniusProjectiveFiltration p M) {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) :
    pairing2 ξ (ProjectiveFiltration.constantLift _ y) ≤ pairing2 (ξ.gradedJetSpace j s c) y := by
  simpa only [ProjectiveFiltration.gradedJetSpace_constantLift, pushforward_eq_of_cancels_on_steps c hy] using ProjectiveFiltration.inner_le_gradedJetSpace ξ (ProjectiveFiltration.constantLift _ y) j s c
theorem sum_gram_le_gram_jet {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) :
    ∑ s, pairing2 (z s) y ≤ pairing2 ((primeFieldInterp z).gradedJetSpace j s c) y :=
  (sum_gram_le_gram_constant_lift z y).trans (gram_constant_lift_le_gram_jet j s (primeFieldInterp z) hy)
variable {z} {n n' : M.F}
theorem jet_gram_eq_sum_and_orthogonal (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s))
    (h₁ : Filtration2.CancelsOnSteps c.z c.z' n) (h₂ : Filtration2.CancelsOnSteps c.z c.z' n') :
    pairing2 ((primeFieldInterp z).gradedJetSpace j s c) n = ∑ s, pairing2 (z s) n ∧
      pairing2 (primeFieldInterp z) (ProjectiveFiltration.constantLift _ n) = ∑ s, pairing2 (z s) n ∧ Orthogonal2 n n' ((primeFieldInterp z).gradedJetSpace j s c) := by
  have : ∑ s, pairing2 (z s) n + ∑ s, pairing2 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.compatible_iff_inner_add_eq_zero (z u)).1 (hk u)
  have := sum_gram_le_gram_jet z j s h₁
  have := sum_gram_le_gram_jet z j s h₂
  have := hn.inner_add_inner_nonpos ((primeFieldInterp z).gradedJetSpace j s c)
  have := gram_constant_lift_le_gram_jet j s (primeFieldInterp z) h₁
  have := sum_gram_le_gram_constant_lift z n
  refine ⟨by linarith, by linarith, ?_⟩
  change pairing2 _ n + pairing2 _ n' = 0; linarith
theorem graded_jet_space_shift_cancel (hn : Filtration2.IsOpposite n n') (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s))
    (h₁ : Filtration2.CancelsOnSteps c.z c.z' n) (h₂ : Filtration2.CancelsOnSteps c.z c.z' n') (t : ℝ≥0) :
    (primeFieldInterp fun s => z s ⊞₂ t • n).gradedJetSpace j s c ⊞₂ ((p + 1) * t) • n' =
      (primeFieldInterp z).gradedJetSpace j s c := by
  obtain ⟨e₁, e₂, hESpec⟩ := jet_gram_eq_sum_and_orthogonal j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) (m • n)).gradedJetSpace j s c = m • n := by
    rw [ProjectiveFiltration.gradedJetSpace_constantLift, pushforward_eq_of_cancels_on_steps c (c.of_equiv2.compatible_smul h₁ m)]
  have hip : pairing2 ((primeFieldInterp z).gradedJetSpace j s c) ((ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) (m • n)).gradedJetSpace j s c) =
      pairing2 (primeFieldInterp z) (ProjectiveFiltration.constantLift _ (m • n)) := by
    rw [hc, ProjectiveFiltration.constantLift_smul, inner_smul_right2, inner_smul_right2, e₁, e₂]
  have h := Filtration2.map_box_of_inner_eq (ApproximableFamily.gradedJetMap j s c) (ApproximableFamily.val_gradedJetMap j s c) (ApproximableFamily.gradedJetMap_top j s c) _ _ hip
  change ProjectiveFiltration.gradedJetSpace _ j s c = ProjectiveFiltration.gradedJetSpace _ j s c ⊞₂ ProjectiveFiltration.gradedJetSpace _ j s c at h
  rw [projective_sum_add_const_smul z hn hk t, h, hc]
  exact (hn.smul m).box_opposite_cancel (hn.compatible_smul_pair ((hn.compatible_iff_params_ok).2 hESpec) m)

end Analytic4
end AuxiliaryTheory.PrimeCoordinates
