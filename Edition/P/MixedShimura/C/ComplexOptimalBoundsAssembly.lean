/- Reading edition
Combines finiteness, analytic toolkit and special-set hypotheses with an optimal-count
bound to prove complex optimal bounds in the mixed setting, then packages the imported
model statement.
-/

import P.MixedShimura.E.EffectiveZilberPinkBothCases
import P.MixedShimura.O.OptimalCountingInputStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial ZilberPink3 ZilberPink3.ProjectiveTransfer
open MixedShimura2.periodMatrix3 (TrivialUnipotentOptimal JointTransferCriterion OptimalWithin2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_mixed_optimal_bounds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (go : UniformThetaBoundsAndRelations) (sp : LevelThreeSpecialSetSpec) (z : TrivialUnipotentOptimal) : ComplexMixedOptimalBounds := by
  intro g r M hM hd Γ h1 hN V hVClosed δ 𝒢 k2 hEq9
  classical
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  have lv := level_condition_of_dvd hM hd
  have hLevel17 : logT 6 g M := lv.mono (by norm_num) le_rfl
  have hRelation3 := (go g M hLevel17).good
  have blockSumEmbedding := b.hMLeB2 g r M _ _ hRelation3
  obtain ⟨⟨blockFamily2, md'⟩, -⟩ := b.hDefMatrix g r M _ _ hRelation3
  obtain ⟨D, -⟩ := exists_linear_coordinate_family l.hMatrixInput blockSumEmbedding md'
  obtain ⟨-, hMain25⟩ := pure_transfer_compatible G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.faithfulEmb k.projTransport b.hB1 b.hMLeB2 b.hDefMatrix b.hBoundInput3 hSpecial3 hRelation3 hM
    dvd_rfl D (sp g M hLevel17 r ⊥ D) h1 hN
  obtain ⟨-, hMain25⟩ := hMain25 V hVClosed
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, hNormBound35, hWidthBound, hCover34, hConclusion11⟩ := z g M lv r δ (up (siegelBlockMatrices g r) (co M) (blockDilation (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨k2 P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [hEq9]
      refine ⟨fun ⟨p, hp, hpMem⟩ P x => ?_, fun h => ⟨blockDilation (M : ℚ) T, ⟨(H.rescale_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := k2 P x
        exact homogeneous_vanishing_proportional y hpMem (coordinates_eq_co_scaled M p ▸ hp.2 P x)
      · rwa [coordinates_eq_co_scaled, block_dilation_cancel (inv_mul_cancel₀ n)]
      · rw [block_dilation_cancel (inv_mul_cancel₀ n)]; exact proportional_refl _⟩
  have sub : {W | MixedShimura2.Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W} ⊆ (fun W' => hull2 (mixedOrbitRel Γ)
      {p ∈ siegelBlockMatrices g r | blockDilation (M : ℚ)⁻¹ p ∈ W'}) '' {W | OptimalWithin2 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := hMain25 W o; ⟨W', x, y.symm⟩
  refine ⟨(hWidthBound.image _).subset sub, ((Set.ncard_le_ncard sub (hWidthBound.image _)).trans (Set.ncard_image_le hWidthBound)).trans
    (hCover34.trans ((Nat.le_mul_self ω).trans hNormBound35)), fun W o c => ?_⟩
  obtain ⟨-, hRest12⟩ := hMain25 W o
  obtain ⟨j, P, p1, p2, hStep16, hProperty2⟩ := exists_homogeneous_vanishing_union (x := fun T => co M T ∘ c) (hWidthBound.subset (Set.sep_subset _ fun W' =>
    F.dim (siegelBlockMatrices g r) (F.coordForm (co M)) W' = MixedShimura2.dim (siegelBlockMatrices g r) (fourierJacobiSums Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) hWidthBound).trans hCover34) fun W' h => by
      have := hConclusion11 W' h.1
      rw [periodMatrix3.complexDimension2, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans hNormBound35, p2, hStep16, fun T t => ?_⟩
  obtain ⟨W', theta_mem_projective_cone, y2, hDimSplit⟩ := hRest12 T t
  rw [coordinates_eq_co_scaled]; exact hProperty2 _ ⟨W', ⟨theta_mem_projective_cone, hDimSplit⟩, y2⟩

theorem projective_transfer_of_hypotheses (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (go : UniformThetaBoundsAndRelations) (sp : LevelThreeSpecialSetSpec) (mu' : SymmetricSubspaceDataExist) (z : TrivialUnipotentOptimal) :
    ComplexJacobiOptimalBounds := by
  intro g n M hM hd Γ hN V hVClosed δ 𝒢 k2 hEq9
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  have hLower := abelianToolkit_holds G.f.hLTwo
  have us := mixed_chart_statement_of_inputs G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.subvarSpec l.dataExists l.algebraic b.hB1 b.hMLeB2
  have lv := level_condition_of_dvd hM hd
  have hLevel17 : logT 6 g M := lv.mono (by norm_num) le_rfl
  have hRelation3 := (go g M hLevel17).good
  have blockSumEmbedding := b.hMLeB2 g (n + 1) M _ _ hRelation3
  obtain ⟨⟨blockFamily2, md'⟩, -⟩ := b.hDefMatrix g (n + 1) M _ _ hRelation3
  obtain ⟨D₀, -⟩ := exists_linear_coordinate_family l.hMatrixInput blockSumEmbedding md'
  obtain ⟨D⟩ := mu' g M hLevel17 (n + 1) (hENondegenerate2 n) cornerLine_isSymm
  have s1 := sp g M hLevel17 _ _ D
  obtain ⟨P, hP⟩ := (l.hOptimalInput g (n + 1)).2.1
  obtain ⟨hUs, -⟩ := pure_transfer_compatible G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.faithfulEmb k.projTransport b.hB1 b.hMLeB2 b.hDefMatrix b.hBoundInput3 hSpecial3 hRelation3 hM
    dvd_rfl D₀ (sp g M hLevel17 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have hModel := (invariants_of_closed_eq hUs D₀.SpecialSet2).2.1 (G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ D₀.model (sp g M hLevel17 _ _ D₀)).1
  obtain ⟨c1, hMain25⟩ := mixed_transfer_compatible H hLower l.hMatrixInput G.f l.subvar k.projTransport b.hB1 b.hMLeB2 b.hBoundInput3 hSpecial3 us
    (jacobi_zero_descent_holds H G.f.hThetaExtension G.f.hTripleForm l.hMatrixInput b.hB1 b.hMLeB2 hLower) hRelation3 hM dvd_rfl D s1 hN V hVClosed
  obtain ⟨-, 𝔶, hSpec, v1, v2, v3, -⟩ := us g n M _ _ hRelation3 D
  have sY : D.SpecialSet2 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (univ2 g n)) := ⟨𝔶, hSpec, v1, v2, v3⟩
  have hPredMem := fun p (h : p ∈ univ2 g n) => (lift_mem_and_project_lift H hLower h).1
  have c2 := closed_up_of_closed_image (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm W → ∀ p ∈ univ2 g n, ∀ t, signMatrix p + firstDiagonalShift g n t ∈ W ↔ signMatrix p ∈ W :=
    fun W c p hp t => mem_closed_of_proportional c (hPredMem p hp) (add_slot_mem_domain H (hPredMem p hp) t)
      ((theta_rel_iff_exists_group_slot H l.hMatrixInput D (hPredMem p hp) (add_slot_mem_domain H (hPredMem p hp) t)).2 ⟨1, one_mem _, t, (arithmeticAction_one_apply _).symm⟩)
  simp only [JacobiRelationDegreeBound, logLift_eq_lift_add_slot] at hEq9 ⊢
  have am : ∀ (x : PreservesUpper g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ monomialEval2 x β = monomialEval2 x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, monomialEval2]
  have hIdealMem : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', monomialsAgreeOnLifts g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (k2 Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, hNormBound35, hWidthBound, hCover34, hConclusion11⟩ := z g M lv (n + 1) (δ + n + 1) (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix V)
   ⟨_, fun Q x => ⟨hIdealMem Q x, fun _ => trivial⟩, by
    rw [upperSet_chartData_eq_closure H hLower l.hMatrixInput blockSumEmbedding D (closed_subset_ambient hVClosed)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := add_slot_mem_domain H (hPredMem p (closed_subset_ambient hVClosed hp)) t
      refine ⟨H.arithmetic_action_mem ((blockSumEmbedding.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := hIdealMem Q h
      refine homogeneous_vanishing_proportional y (((blockSumEmbedding.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(hEq9 p (closed_subset_ambient hVClosed hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (closed_subset_ambient hVClosed hp) t)]
    · obtain ⟨p, hp, t, x⟩ := exists_lift_of_monomial_relations H hLower b.hB1 h.1 (blockSumEmbedding.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := blockSumEmbedding.sep _ (add_slot_mem_domain H (hPredMem p hp) t) T h.1 (x ▸ proportional_refl _)
      exact ⟨γ, a, _, ⟨p, (hEq9 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at hNormBound35
  have of := fun W => optimal_transfer_of_slot_invariant G l k b hRelation3 s1 hModel c2 (W := W)
  have sub : {W | MixedShimura2.Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W} ⊆ (fun W' => hull2 (jacobiOrbitRel Γ)
      {p ∈ univ2 g n | signMatrix p ∈ W'}) '' {W | OptimalWithin2 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := hMain25 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(hWidthBound.image _).subset sub, ((Set.ncard_le_ncard sub (hWidthBound.image _)).trans (Set.ncard_image_le hWidthBound)).trans
    (hCover34.trans ((Nat.le_mul_self ω).trans hNormBound35)), fun W o c => ?_⟩
  obtain ⟨-, hRest12⟩ := hMain25 W o
  obtain ⟨j, Q, p1, p2, hStep16, hProperty2⟩ := exists_homogeneous_vanishing_union (x := fun T => co M T ∘ c) (hWidthBound.subset (Set.sep_subset _ fun W' =>
    F.dim (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W' = MixedShimura2.dim (univ2 g n) (jacobiPolynomialFunctions Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) hWidthBound).trans hCover34) fun W' h => by
      have := hConclusion11 W' h.1
      rw [periodMatrix3.complexDimension2, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans hNormBound35, p2, hStep16, fun p hp t => ?_⟩
  obtain ⟨W', theta_mem_projective_cone, y2, hDimSplit⟩ := hRest12 p hp
  exact hProperty2 _ ⟨W', ⟨(of W' theta_mem_projective_cone).1, (subvariety_dim_succ_of_slot G l k b hRelation3 theta_mem_projective_cone.1).2.trans (congrArg (· + 1) hDimSplit)⟩,
    (st W' theta_mem_projective_cone.1.1 p (closed_subset_ambient o.1.1 hp) t).2 y2⟩

theorem pass (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) : JointTransferCriterion := fun hSpecial3 go al mu' z =>
  have sp : LevelThreeSpecialSetSpec := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨complex_mixed_optimal_bounds G l k b hSpecial3 go sp z, projective_transfer_of_hypotheses G l k b hSpecial3 go sp mu' z⟩
end MixedShimura2.ProjectiveTransfer
