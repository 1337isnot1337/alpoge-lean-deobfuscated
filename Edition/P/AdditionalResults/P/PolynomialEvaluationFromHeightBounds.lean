/- Reading edition
Combines linear coordinate representations and symmetric height estimates to show that two
admissible evaluations of a polynomial agree and lie in the prescribed image.
-/

import P.Heights.C.CanonicalHeightReductionStatements
set_option autoImplicit false

theorem CanonicalHeights2.P.evaluation_eq_and_mem_of_height_bounds (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (theta_height_consequence_of_comparison : CanonicalHeights2.ThetaCanonicalHeightApproximation) : CanonicalHeights2.EmbeddingCanonicalHeightAgreement := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, hEmb, -⟩ := s.emb.exceptionRateNNReal
  have q := (theta_height_consequence_of_comparison _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, hEmb⟩).1
  have e : ∀ P, CanonicalHeights2.ht (s.y (CanonicalHeights2.up A P)) = c.logHeight3 P := ((projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.logHeight3 (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (CanonicalHeights2.ht ∘ s.y) (n • CanonicalHeights2.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (CanonicalHeights2.ht ∘ s.y) (map_nsmul (CanonicalHeights2.up A) n P)))
  have e2 : ∀ P, CanonicalHeights2.canonicalHeight3 c.logHeight3 P = CanonicalHeights2.canonicalHeight3 (CanonicalHeights2.ht ∘ s.y) (CanonicalHeights2.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
