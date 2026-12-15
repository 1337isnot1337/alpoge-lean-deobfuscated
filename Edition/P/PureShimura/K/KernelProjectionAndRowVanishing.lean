/- Reading edition
Constructs a complex projection whose kernel is the common kernel of the domain's adjoint
family and commutes with the adjoint action, and shows jet rows vanish on that kernel.
-/

import P.PureShimura.S.SpecializationOfMatrixEntriesAndFrames

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (mem_periodPoints_of_mem_domain)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n : ℕ} (c : FiniteCoords μ n) {y : Vec2 D.n ℝ} {ι : Type}

theorem exists_kernel_projection_commuting (D : Datum2) : ∃ e : SquareMatrix D.n ℂ, ∀ x, (stripRegion D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, hExSpec⟩ := scaleFactor5.SpanProjection.ex D
  refine ⟨_, fun x => ⟨⟨fun h => scaleFactor5.SpanProjection.defectIdeal hExSpec EntrywiseAnalyticAt.P.base_point_mem_domain (neg_ne_zero.2 I_ne_zero) scaleFactor5.SpanProjection.ad_mulVec_mem_localEigenSpace
    (fun w m => m.self_of_nhdsWithin EntrywiseAnalyticAt.P.base_point_mem_domain) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (permutationTags z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (scaleFactor5.SpanProjection.flip_conjugate_holds D e hExSpec).2.1 x⟩⟩
  rw [Datum2.complexAdjoint, ← scaleFactor5.SpanProjection.projection_complex_fixes_point hExSpec hy, ← ((scaleFactor5.SpanProjection.flip_conjugate_holds D e hExSpec).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem eq_of_values_agree [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.weightedSimplex y → (∀ i, a i ∈ μ.O y) → ∃ z, consistentBlockSum μ y u z ∧ consistentBlockSum μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := exists_common_point (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact eq_of_eventually_same_value m (((regular_eventually_nhds (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (xi_mem_local_ring m o _)⟩⟩).and (eventually_mem_local_ring m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem row_dot_kernel_eq_zero (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (r : c.weightedSimplex y) {x : Vec2 D.n ℂ} (h : stripRegion D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (iterated_derivation_specializes r w b _).2.symm.trans
  ((congrArg _ ((row_dotProduct c _ _ _).symm.trans ((aevalTower_aeval_scaled D K μ n c).1 _ h _ _))).trans (consistentBlockSum.topPath r.1).2)
theorem entrywiseSpecializes.ad (hy : y ∈ D.X) {ζ : Vec2 D.n μ.M} {z} (h : ∀ i, consistentBlockSum μ y (ζ i) (z i)) : entrywiseSpecializes μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  entrywiseSpecializes.continuous_ad hy (fun _ _ _ => consistentBlockSum.int hy _) h
theorem annihilate_ad (hy : y ∈ D.X) {p : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ p = I • p) (z : Vec2 D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • permutationTags y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D _ _ = 0
      rw [FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, FunctionalTranscendence.WronskianJacobian.killingForm_ad_skew, mulVec_mulVec, EntrywiseAnalyticAt.P.exists_fourth_roots hy e, zero_mulVec]
      simp)))
  rw [ad_add, add_mulVec, add_right_comm, mulVec_add, a, add_zero, ad_smul, smul_mulVec, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq]
  simp only [Datum2.complexAdjoint, mulVec_add, mulVec_smul, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector (mem_periodPoints_of_mem_domain hy)]
  match_scalars <;> ring_nf <;> simp

theorem admissibility_along_disc (idealUnit : N.domainAutomorphismProperties) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) {ζ : Vec2 D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := exists_kernel_projection_commuting D
  have rowBlockSum := fun y (r : c.weightedSimplex y) u e k => (⟨row_mem2 r u e k, rfl⟩ : consistentBlockSum μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.weightedSimplex y → (∀ i, ζ i ∈ μ.O y) → entrywiseSpecializes μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.complexAdjoint y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • permutationTags y + p) ^ 3 = ad D.L ℂ (-I • permutationTags y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • permutationTags y + p) :=
    fun y r o => by
      have d := fun u e => (consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, hStep16, hSecondBound, hThirdBound⟩ := hPoint4 idealUnit aevalTower_aeval_scaled r (fun b => (d _ b).trans (h0 b ▸ (consistentBlockSum.topPath r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((consistentBlockSum.one2 r.1).neg2 r.1).2, (consistentBlockSum.topPath r.1).2])
      refine ⟨entrywiseSpecializes.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 hStep16.1).mul_right_cancel ?_, ?_⟩
      · rw [← hSecondBound, ← (SemiconjBy.pow_right (hStep16.2 _) 3).eq, ← hStep16.2, ad_smul, _root_.smul_pow, ad_complex_cube (mem_periodPoints_of_mem_domain r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.negI_mul_negI]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at hThirdBound
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ hThirdBound
  have kl : ∀ y, c.weightedSimplex y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (row_dot_kernel_eq_zero aevalTower_aeval_scaled r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => eq_of_values_agree c ζ fun y r o => ?_, fun e => funext fun j => eq_of_values_agree c ζ fun y r o => ?_,
    fun v h u e => eq_of_values_agree c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, hStep16⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (consistentBlockSum μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) fun k => a k j)⟩
    rw [← mul_assoc, hStep16, cm, mul_assoc, ← mul_assoc ε, hStep16, cm, mul_assoc, hStep16, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, hStep16⟩ := pt y r o
    refine ⟨_, consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r [] e) fun k => a k j, (congrArg (consistentBlockSum μ y _) ?_).mp (consistentBlockSum.neg2 r.1 (rowBlockSum y r [] e j))⟩
    have := (((aevalTower_aeval_scaled D K μ n c).2 y r).1 _).1.2 (annihilate_ad r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun hStep16.symm k) j))
  · obtain ⟨a, p, p1, -, hStep16⟩ := pt y r fun i => o (.inl i)
    have colBlockSum := fun i => (⟨o (.inr i), rfl⟩ : consistentBlockSum μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) fun k => consistentBlockSum.ofReal_dotProduct r.1 (a k) colBlockSum, (congrArg (consistentBlockSum μ y _) (kl y r u e _ _ ?_)).mp
      (consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) colBlockSum)⟩
    have := (hε _).1.1 ((((aevalTower_aeval_scaled D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (consistentBlockSum.ofReal_dotProduct r.1 (rowBlockSum y r u e) colBlockSum).2.symm.trans (h u e l ▸ (consistentBlockSum.topPath r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, hStep16, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, ad_add, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), EntrywiseAnalyticAt.P.exists_fourth_roots r.1 p1, zero_mulVec, add_zero, ad_smul, smul_mulVec,
      show ad D.L ℂ (permutationTags y) *ᵥ _ = _ from FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain r.1) _, smul_smul]
    simp

end PureShimura2.matrixSubring2.P
