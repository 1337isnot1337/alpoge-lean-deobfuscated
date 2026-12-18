/- Reading edition
Combines a theta function construction, algebraic input, coordinate comparison, and
compatibility of endomorphisms with addition and Galois actions.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.R.RationalPeriodMapsAndGroupHomomorphisms
set_option autoImplicit false

open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix CanonicalHeights2 CanonicalHeights2.P.InducedByPeriodMap in
theorem CanonicalHeights2.P.indicator2 (theta_data_of_period_lattice_map : CanonicalHeights2.LevelFourThetaPullback) (alg : CanonicalHeights2.ThetaAlgebraicityFromTorsion) (theta_pair_coordinates_result : CanonicalHeights2.PairedCoordinatesCutOutByTorsion) (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) : CanonicalHeights2.InducedHomFamilyExists := by
  intro K _ A m c s T _ x τ ρ hRho
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have hSg := s.hFinMod.sg
  have hπ : ∀ a, (remaining_condition s.X.Ω (withTensor a), s.π a) ∈ s.u := fun a => (s.emb.inducedMap.2 _ _).2 (s.hAnalytic2 a).symm
  have hΛ : ∀ a, remaining_condition s.X.Ω a ∈ s.Λ → a ∈ standardLattice2 A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.inducedMap.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, hT3, hT4⟩ := s.emb.exceptionRateNNReal
  obtain ⟨P', hP'⟩ := ofList2 hSg
  have hSurj : ∀ z, ∃ b, remaining_condition s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : RationalPeriodMap A.dim (8 * A.dim), ∃ F : GeometricPoint2 A →+ T, ψ ∈ s.Hom → CanonicalHeights2.InducedByPeriodMap s ρ ψ F ∧ weightedSimplex s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := exists_addMonoidHom_isLevelStructure theta_data_of_period_lattice_map alg theta_pair_coordinates_result B sg hSg hRho hπ hΛ t0 t1 t2 hT3 hT4 hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (huSpec3 sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => hRho.inj ((u _ _ _ (hπ a) (hN a)).trans (hRho.tor _).symm), fun k => inj B sg hSg hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => hRho.inj ?_, fun f a ha2 ha hf p => hRho.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, remaining_condition s.W (withTensor ((ψ - ψ') a)) = (N - N') *ᵥ remaining_condition s.X.Ω (withTensor a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((progression2 _).map_sub _ _)
    obtain ⟨z, w⟩ := B.jet_block_map_eq_top p
    obtain ⟨b, hb⟩ := hSurj (N *ᵥ z)
    obtain ⟨b', hb'⟩ := hSurj (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (endomorphism_push_properties K A m c s f ha2).2.2.2
    have e := eq_zero_of_zsmul_eq_zero B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.jet_block_map_eq_top p
    obtain ⟨b, hb⟩ := hSurj (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
