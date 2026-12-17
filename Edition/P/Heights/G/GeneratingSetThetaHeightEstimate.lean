/- Reading edition
Combines coordinate models, bounded endomorphism generation and induced height estimates
to bound theta heights in terms of a generating set’s canonical height threshold.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.A.AdditivityAndPowerEstimates
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module Additive NumberField
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)

theorem PowerBoundArithmetic.sub2 {K : Ground2} {A : AbelianVariety2 K} {m : ℕ} {c : ImportedEmbedding A m} (s : EmbeddingPeriodData c) {a b : RationalPeriodMap A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v hv => sub_mem (h2 v hv) (h4 v hv)⟩
  obtain ⟨P, hP⟩ := s.hFinMod.sg.exists_differential_equiv_rat
  have r : ∀ p q : RatCharSpace (Fin (8 * A.dim)), withTensor (p - q) = withTensor p - withTensor q := fun p q => by ext <;> simp [withTensor]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hPeriodBounds2 : CanonicalHeights2.PeriodReductionNumericalBounds) (hUltraproduct : CanonicalHeights2.DimensionUltraproduct) (projective_equivariance_of_torsion : CanonicalHeights2.ClosureAndGaloisTransferFromTorsion) (periodPoints2 : CanonicalHeights2.MainStatement2) (consequence_of_torsion_point_inputs : CanonicalHeights2.BoundedPeriodEndomorphismGeneration) (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties)
    (eight_block_decomp_of_endomorphism_push : CanonicalHeights2.EightBlockHomDecomposition) (ind : CanonicalHeights2.InducedHomFamilyExists) (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain) (rat : CanonicalHeights2.RationalImageAndCanonicalHeightBound) : CanonicalHeights2.ThetaHeightBoundOfGeneratingSet := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := periodPoints2 _ s.e s.W s.κ s.ε s.θ s.hFinMod
  have hFinMod := model_bound_of_growth_and_coordinates K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, hPsiSpec, hPsiExtra⟩ := eight_block_decomp_of_endomorphism_push K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, hCSpec⟩ := (projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding
  obtain ⟨u1, hu1⟩ := hUltraproduct _ T _ s.k _ _ x _ τ hFinMod
  have hLNe : s.l ≠ 0 := s.un.iso.ne
  have sp := consequence_of_torsion_point_inputs _ s.e s.W s.κ s.ε s.θ s.hFinMod s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := PowerBoundArithmetic.real_power_bound B _ _ _ _ _ _ _ finrank_pos s.fd.2 (slot_degree_growth_bounds.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (slot_degree_growth_bounds.2.1 5 _)) (hPeriodBounds2 _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨hZeroMem, hFZero⟩, hNegMem, ad, hScaleChain⟩ := PowerBoundArithmetic.additive_of_sub_closed s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨PowerBoundArithmetic.sub2 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : RationalPeriodMap (8 * A.dim) (8 * A.dim), (IsIsogenyBounded s.W s.W C y ∧ ∀ l ∈ intLattice _, y l ∈ intLattice _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(hPsiSpec C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : RationalPeriodMap (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights2.RationalPoints A),
    (IsIsogenyBounded s.W s.W C y ∧ ∀ l ∈ intLattice _, y l ∈ intLattice _) ∧ c.canonicalHeight8 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have hClosureMem : ∀ P, c.canonicalHeight8 P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | IsIsogenyBounded s.W s.W C y' ∧ ∀ l ∈ intLattice _, y' l ∈ intLattice _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, hFZero]; exact ⟨hZeroMem, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (hNegMem _ ha.1).2]; exact ⟨(hNegMem _ ha.1).1, neg_mem ha.2⟩
  have hImageMem : ∀ i, ∀ R ∈ CanonicalHeights2.module {P | c.canonicalHeight8 P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, hy1, y2, hY2Spec⟩ := hPsiExtra f i hf
    obtain ⟨hHomMemOfComp, hClosureMemOfComp⟩ := hClosureMem P hP y (sp y hy1 y2)
    have hCompEq : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := hY2Spec
    rw [hCompEq] at hHomMemOfComp hClosureMemOfComp
    rw [(hF _ (hScaleChain _ (e1 i).1 _).1).2.2.2.2.2 f a hf hHomMemOfComp a2, ← (endomorphism_push_properties K A m c s f hf).2.2.1] at hClosureMemOfComp
    exact hClosureMemOfComp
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
  obtain ⟨r1, r2⟩ := hu1 _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (hPsiSpec C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => hFinMod.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (hTauMem a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights2.P
