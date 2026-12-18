/- Reading edition
Combines four auxiliary hypotheses, including a fixed-vector condition and an intermediate
conclusion, to establish the canonical height generation condition.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.L.LatticeSpanSaturationAndTorsionLifts
set_option autoImplicit false

open CategoryTheory CanonicalHeights2.P.GeneralPosition2

theorem CanonicalHeights2.P.gen (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (hul : CanonicalHeights2.SubgroupClosurePeriodSubspace) (hbStep : CanonicalHeights2.DensePeriodSubspaceIsTop) (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) : CanonicalHeights2.PrimeToPTorsionGeneration := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp hPrimeCond P hP
  obtain ⟨H, ϑ, t1, -, t2, hEmbSpec, hEmbExtra, -⟩ := s.emb.exceptionRateNNReal
  have b := s.emb.base
  choose ad eqv hMemGen2 N hN using fun f : {f : endAlgebra A // IsMonHom f} => endomorphism_push_properties K A m c s f.1 f.2
  let φ : {f : endAlgebra A // IsMonHom f} → GeometricPoint2 A →+ GeometricPoint2 A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, hUSpec⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, hEmbSpec⟩
  have s1 := sub2 (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := height_bound_of_growth_and_placement (fun f => (N f).mulVecLin) U u1
  have top := hbStep _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 hEmbSpec hEmbExtra (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding).2.2.2.2 {Q | n₀ • Q ∈ CanonicalHeights2.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (exists_pair_nsmul_sub_mem_iSup_map (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.jet_block_map_eq_top (up A '' S) n₁ (fun z a ha h => (hUSpec z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, hMemGen2 ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.jet_block_map_eq_top P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, hkMem, hk⟩ := exists_nsmul_mem_closure_of_mem_span s.Λ b.localShiftPoint.1 b.localShiftPoint.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine mem_subgroup_of_torsion_lift_in_closure (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp hPrimeCond (fun f z a n' h1 h2 h3 h4 => ?_) hz hP hkMem hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (hUSpec z a h2).1 h1, h3, h4, rfl⟩
