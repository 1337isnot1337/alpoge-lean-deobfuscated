/- Reading edition
Transports theta uniformizations through group and coordinate equivalences and constructs
an abelian variety realizing the supplied coordinate model under the stated hypotheses.
The lemma `move` transports a theta embedding along group and coordinate equivalences.
The lemma `coord3` builds the abelian variety and its theta embedding. The fields
`hTheta30` and `hHerm2` carry the theta and Hermitian data.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.T.TorsionCountingAndCoordinateReindexing
set_option autoImplicit false

namespace CanonicalHeights2.P.ThetaUniformizationTransport
open CanonicalHeights2.P.ThetaCoordinateProperties

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : FaithfulThetaEmbedding e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, NonzeroScalarProportional (y P) (x (θ P) ∘ σ)) :
    ∃ u', FaithfulThetaEmbedding e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.localShiftPoint, f.base.consequence_of_common_and_shared, fun a => (f.base.jet_block_map_eq_top _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.hTheta30.hHerm2, differentiable_pi.2 fun j => differentiable_pi.1 f.hTheta30.diff (σ.symm j),
      fun l hl => (f.hTheta30.remaining_condition l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (eq_of_comp_equiv_symm_eq σ h), fun z a h => ?_, fun z w c h => f.inj z w c (eq_of_comp_equiv_symm_eq σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem coord3 (mod : DefiningMatrixHeightBound) (is_galois_of_algebraic_alg_closed : GaloisActionOnDomainPoints) (vr : AbelianVarietyOfProjectiveGroup) (exists_period_and_coordinate_data : CoordinateRankEmbeddingExists) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : GroundField} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : ProjectiveHeightData k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : ArithmeticCore.AbelianHeights2.AbelianVariety2 k) (_ : ImportedEmbedding A (Fintype.card ι)) (θ : GeometricPoint2 A ≃+ T), (∀ a, Corresponds k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), FaithfulThetaEmbedding e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.ResidueVector q.hSupported6 M.inj (fun y hy h => M.cut y hy fun p hp => by
    obtain ⟨P, hP⟩ := tripleForm p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.right_base_of_compatible_forms.exists_torsion_mul_eval_ne_zero fun γ a =>
      (is_galois_of_algebraic_alg_closed ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := exists_period_and_coordinate_data k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, hBoundH, hBoundTheta, hRateLe⟩ := E.exceptionRateNNReal
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, hBoundH, hBoundTheta, hRateLe⟩ θ σ x (h1 y E.projective_chart_result_of_embedding)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end CanonicalHeights2.P.ThetaUniformizationTransport

theorem CanonicalHeights2.P.domain_theta_embedding_of_rank_embedding (mod : CanonicalHeights2.DefiningMatrixHeightBound) (is_galois_of_algebraic_alg_closed : CanonicalHeights2.GaloisActionOnDomainPoints) (vr : CanonicalHeights2.AbelianVarietyOfProjectiveGroup) (exists_period_and_coordinate_data : CanonicalHeights2.CoordinateRankEmbeddingExists) : CanonicalHeights2.DomainThetaEmbeddingExists := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := CanonicalHeights2.P.ThetaUniformizationTransport.coord3 mod is_galois_of_algebraic_alg_closed vr exists_period_and_coordinate_data M e
  exact ⟨_, h⟩
