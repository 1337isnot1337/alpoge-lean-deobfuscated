/- Reading edition
Combines geometric, arithmetic and growth estimates to bound theta coordinate heights and
give a positive lower bound for a qualifying small point threshold. The hypothesis
named `periodPoints2` supplies the period data. The names `canonicalHeight8` and
`canonicalHeight3` are two height functions, on rational points and on group elements.
The name `remaining_condition` is a function here, and the field `localShiftPoint`
records lattice membership.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.G.GeneratingSetThetaHeightEstimate
import P.Heights.L.LiftingPeriodPreservingMatrices
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module Additive NumberField
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)

theorem small_point_threshold_and_theta_bound (ack_discriminant_bounds_of_growth : CanonicalHeights2.SmallPointNumericalBounds) (subgroup_bound_of_coset_cover : CanonicalHeights2.ModelHeightBoundOfLinearDescent) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality) (complete_theta_embedding_exists : CanonicalHeights2.CompleteThetaEmbeddingExists) (hThetaBounds : CanonicalHeights2.ThetaTorsionAndClosedSubgroupBounds) (inv : CanonicalHeights2.NegationMatrixFixingTwoTorsion)
    (iso : CanonicalHeights2.LinearDescentOfTrivialTorsionFiber) (projective_equivariance_of_torsion : CanonicalHeights2.ClosureAndGaloisTransferFromTorsion) (periodPoints2 : CanonicalHeights2.MainStatement2) (consequence_of_torsion_point_inputs : CanonicalHeights2.BoundedPeriodEndomorphismGeneration) (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (eight_block_decomp_of_endomorphism_push : CanonicalHeights2.EightBlockHomDecomposition) (ind : CanonicalHeights2.InducedHomFamilyExists) (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties)
    (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain) (rat : CanonicalHeights2.RationalImageAndCanonicalHeightBound) : CanonicalHeights2.ThetaHeightBoundByFieldDegree := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := periodPoints2 _ s.e s.W s.κ s.ε s.θ s.hFinMod
  have hFinMod := model_bound_of_growth_and_coordinates K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, hPsiSpec, hPsiExtra⟩ := eight_block_decomp_of_endomorphism_push K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, hCSpec⟩ := (projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding
  obtain ⟨L', G, eq, hGSpec, -⟩ := mod _ T _ s.k _ _ x _ τ hFinMod
  obtain ⟨u1, hU1Spec⟩ := extended_group_law_consequences _ T x L' eq.ResidueVector
  obtain ⟨Λ, u, H, ϑ, hFaithful, hBox, hCompactReps⟩ := complete_theta_embedding_exists _ s.e s.W s.κ s.ε s.θ s.hFinMod T x τ ρ pt
  obtain ⟨J, hJSpec, hJExtra⟩ := inv _ s.e s.W s.κ s.ε s.θ s.hFinMod T x τ ρ pt
  have hLNe : s.l ≠ 0 := s.un.iso.ne
  have sp := consequence_of_torsion_point_inputs _ s.e s.W s.κ s.ε s.θ s.hFinMod s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := PeriodActionLifts.absorb_factors_into_degree_power _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((ack_discriminant_bounds_of_growth _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨hZeroMem, hFZero⟩, hDiffBound, ad, hScaleChain⟩ := PowerBoundArithmetic.additive_of_sub_closed s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨PowerBoundArithmetic.sub2 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : RationalPeriodMap (8 * A.dim) (8 * A.dim), (IsIsogenyBounded s.W s.W C y ∧ ∀ l ∈ intLattice _, y l ∈ intLattice _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(hPsiSpec C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : RationalPeriodMap (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights2.RationalPoints A),
    (IsIsogenyBounded s.W s.W C y ∧ ∀ l ∈ intLattice _, y l ∈ intLattice _) ∧ c.canonicalHeight8 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have hClosureMem : ∀ P, c.canonicalHeight8 P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | IsIsogenyBounded s.W s.W C y' ∧ ∀ l ∈ intLattice _, y' l ∈ intLattice _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, hFZero]; exact ⟨hZeroMem, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (hDiffBound _ ha.1).2]; exact ⟨(hDiffBound _ ha.1).1, neg_mem ha.2⟩
  have hImageMem : ∀ i, ∀ R ∈ CanonicalHeights2.module {P | c.canonicalHeight8 P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, hRel25, y2, hY2Spec⟩ := hPsiExtra f i hf
    obtain ⟨hHomMem, hImageClosureMem⟩ := hClosureMem P hP y (sp y hRel25 y2)
    have hCompEq : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := hY2Spec
    rw [hCompEq] at hHomMem hImageClosureMem
    rw [(hF _ (hScaleChain _ (e1 i).1 _).1).2.2.2.2.2 f a hf hHomMem a2, ← (endomorphism_push_properties K A m c s f hf).2.2.1] at hImageClosureMem
    exact hImageClosureMem
  have hTauMem : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := hScaleChain _ (hScaleChain _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := PowerBoundArithmetic.isBetweenAt_of_affine (ψ i) n0 hLNe (s.φ i b)
    have h2 := ((projective_equivariance_of_torsion (GeometricPoint2 A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (hFinMod.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (hCSpec {R | n • R ∈ CanonicalHeights2.module {P | c.canonicalHeight8 P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact hImageMem i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  have hGoodS : ∀ b ∈ S, Corresponds s.k (x b) ∧ canonicalHeight3 (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (hPsiSpec C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have hDense : ∀ b, b ∈ valClosure x (AddSubgroup.closure S) := fun b e p hp => hFinMod.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (hTauMem a) e p hp)
  have hClosureGood : ∀ b ∈ AddSubgroup.closure S, Corresponds s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (hGoodS b hb).1
    | zero => exact hGSpec
    | add a b _ _ ha hb => exact (hU1Spec s.k eq.hSupported6 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (hU1Spec s.k eq.hSupported6 0 a hGSpec ha).2
  have hSurj : ∀ z, ∃ b, remaining_condition s.W b = z := fun z => s.hFinMod.sg.exists_differential_equiv_rat.elim fun P hP => hP ▸ P.surjective z
  have hLattice : CompatibleSystem Λ u (AddSubgroup.closure S) := fun N hN => PeriodActionLifts.diagonal_equalizer_stable hFaithful.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', hRel25, y2⟩ := PeriodActionLifts.exists_lattice_map_of_period_action (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := hSurj (N *ᵥ remaining_condition s.W a)
      exact ⟨a', (hBox.localShiftPoint a').1 (by rw [e]; exact hN _ ((hBox.localShiftPoint a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨hHomMem, hImageClosureMem⟩ := hClosureMem P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (hRel25 (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.jet_block_map_eq_top (up A P)
    obtain ⟨v, hVEq⟩ := hSurj (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := hSurj (N *ᵥ remaining_condition s.W v)
    refine ⟨remaining_condition s.W v, _, hImageClosureMem, (hBox.inducedMap _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz hVEq), ?_⟩
    have := (hBox.inducedMap _ _).2 ((hF _ hHomMem).1 (N * N₁) (fun a => (hRel25 ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', hVEq, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := subgroup_bound_of_coset_cover _ T _ s.k _ _ x _ τ hFinMod _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((hThetaBounds _ _ _ s.e Λ u H ϑ x hFaithful).1 _ (PeriodActionLifts.hkName 5 _ le_rfl)) hGoodS hDense fun σ =>
      iso _ T _ s.k _ _ x _ τ hFinMod s.e _ Λ u H ϑ s.W ρ J _ σ hFaithful hBox hCompactReps hJSpec hJExtra hClosureGood hDense hLattice
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights2.P
