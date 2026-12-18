/- Reading edition
Combines generation by dense cyclic orbits with a height gap for generating sets to lower
bound canonical heights under rationality and polynomial vanishing hypotheses.
Warning: `is_galois_of_algebraic_alg_closed` is the Galois action input, not an
if-and-only-if statement about algebraic closure.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.H.HomogeneousMonomialCoordinates
import P.Heights.C.CyclicOrbitHeightGapLemmas
set_option autoImplicit false

namespace CanonicalHeights2.P.CyclicOrbitHeightGap
theorem topPath : ForAllPeriodSetups fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : GeometricPoint2 A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.jet_block_map_eq_top a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : Ground2} {A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K} {S : Set (RationalPoints A)} {P : RationalPoints A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (RationalPoints A)), IsDefinedOn R O) : IsContentGenerator S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem importedHeightGapProof (hk : ProjectiveHeightLaws) (extended_group_law_consequences : SubgroupClosureAndRationality) (mod : DefiningMatrixHeightBound) (base_witness_of_siegel_input : PeriodSetupExists) (can : EmbeddingCanonicalHeightAgreement) (is_galois_of_algebraic_alg_closed : GaloisActionOnDomainPoints) (fin : ThetaTorsionAndClosedSubgroupBounds) (var : AbelianVarietyOfProjectiveGroup) (small_point_threshold_and_theta_bound : ThetaHeightBoundByFieldDegree) :
    ForAllProjectiveHeightData fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, Corresponds k (x (m • a))) →
      (∀ p q, VanishesToOrder (fun m : ℤ => x (m • a)) (p * q) → VanishesToOrder (fun m : ℤ => x (m • a)) p ∨ VanishesToOrder (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * canonicalHeight3 (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 hCorresponds ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (extended_group_law_consequences ι T x L eq.ResidueVector).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, hGamma⟩ := sub2 (fun e R h => (ThetaLevelComparison.exists_coeffVector_of_homogeneous Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (is_galois_of_algebraic_alg_closed ι T D k R β x ξ τ M) hCorresponds ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.ResidueVector.ne a, fun a b => eq.ResidueVector.add a b⟩ eq.hSupported6
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 hGamma
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using hCorresponds 1)
  obtain ⟨s⟩ := base_witness_of_siegel_input k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (topPath k A _ c s o _)).trans (map_zero θ))))
  have e : c.canonicalHeight8 P = canonicalHeight3 (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (height_eq_of_reindex_and_proportional hk σ (v1 _ s.emb.projective_chart_result_of_embedding _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold canonicalHeight3
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, hSum, hRate, hOrth⟩ := s.emb.exceptionRateNNReal
    have o := Set.encard_le_encard_of_injOn (f := fun b : GeometricPoint2 A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, hSum, hRate, hOrth⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (small_point_threshold_and_theta_bound k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end CanonicalHeights2.P.CyclicOrbitHeightGap

open CanonicalHeights2.P.CyclicOrbitHeightGap in
theorem CanonicalHeights2.P.height_gap_of_embedded_domain_inputs (hk : CanonicalHeights2.ProjectiveHeightLaws) (ql : CanonicalHeights2.QuadraticHeightLaws) (extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (periodPoints2 : CanonicalHeights2.MainStatement2) (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (base_witness_of_siegel_input : CanonicalHeights2.PeriodSetupExists) (eight_block_decomp_of_endomorphism_push : CanonicalHeights2.EightBlockHomDecomposition)
    (ind : CanonicalHeights2.InducedHomFamilyExists) (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain) (can : CanonicalHeights2.EmbeddingCanonicalHeightAgreement) (rat : CanonicalHeights2.RationalImageAndCanonicalHeightBound) (is_galois_of_algebraic_alg_closed : CanonicalHeights2.GaloisActionOnDomainPoints) (complete_theta_embedding_exists : CanonicalHeights2.CompleteThetaEmbeddingExists) (fin : CanonicalHeights2.ThetaTorsionAndClosedSubgroupBounds) (var : CanonicalHeights2.AbelianVarietyOfProjectiveGroup) (small_point_threshold_and_theta_bound : CanonicalHeights2.ThetaHeightBoundByFieldDegree)
    (tor : CanonicalHeights2.ConditionalRationalTorsionBound) (bounded_multiple_with_prime_vanishing : CanonicalHeights2.BoundedMultipleWithPrimeVanishing) (ack_discriminant_bounds_of_growth : CanonicalHeights2.SmallPointNumericalBounds) : CanonicalHeights2.SmallPointCountByFieldDegree := by
  intro cg K _ A m c
  obtain ⟨s⟩ := base_witness_of_siegel_input K A m c
  have inj := (projective_chart_result_of_embedding K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((topPath K A m c s z _).trans (topPath K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := periodPoints2 _ s.e s.W s.κ s.ε s.θ s.hFinMod
  obtain ⟨ψ, h1, -, h3, -⟩ := eight_block_decomp_of_endomorphism_push K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, hF2, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := model_bound_of_growth_and_coordinates K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, hLam, -⟩ := complete_theta_embedding_exists _ s.e s.W s.κ s.ε s.θ s.hFinMod T x τ ρ p
  obtain ⟨hFin, two⟩ := fin _ _ T _ Λ u H ϑ x hLam
  obtain ⟨hAck, hDisc, -⟩ := (ack_discriminant_bounds_of_growth A.dim).1 (Nat.pos_of_ne_zero z)
  have n := two_mul_pow_le_of_exponent_bound d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) hAck (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (CanonicalHeights2.up A P)) (fun P hP => ?_) ((hF2 h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (hFin _ (two_mul_eight_mul_le_ack_five _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun hContra => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := bounded_multiple_with_prime_vanishing cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := importedHeightGapProof hk extended_group_law_consequences mod base_witness_of_siegel_input can is_galois_of_algebraic_alg_closed fin var small_point_threshold_and_theta_bound _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => hContra (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.canonicalHeight8 (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.canonicalHeight8 P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact false_of_incompatible_height_bounds d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) hDisc hn o w hP (q.1 P)
